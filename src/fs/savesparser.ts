import { AssertionSystem } from "./assertion.js";
import { ASTParser } from "./astparser.js";
import { Deduction, DeductionStep, FormalSystem, Proposition } from "./formalsystem.js";
import { FSGui } from "./gui.js";
import { initFormalSystem } from "./initial.js";
import { RuleParser } from "./metarule.js";
import { TR } from "../lang.js";
type SerilizedDeductionStep = [string, number[], string[]];
type SerilizedDeduction = [string, string, SerilizedDeductionStep[]] | [string, string, SerilizedDeductionStep[], string[]];
type SerilizedProposition = [string, SerilizedDeductionStep];


const astparser = new ASTParser;
export class SavesParser {
    creative = false;
    constructor(creative?: boolean) {
        this.creative = creative;
        this.bug260616fixer.fixbug260616 = true;
    }
    serializeDeductionStep(s: DeductionStep) {
        return [
            s.deductionIdx, s.conditionIdxs,
            s.replaceValues.map(v => astparser.stringifyTight(v))
        ] as SerilizedDeductionStep;
    }
    serializeProposition(p: Proposition): SerilizedProposition {
        const value = astparser.stringifyTight(p.value);
        const step = p.from ? this.serializeDeductionStep(p.from) : null;
        return [value, step];
    }
    deserializeDeductionStep(v: SerilizedDeductionStep): DeductionStep {
        return { conditionIdxs: v[1], deductionIdx: v[0], replaceValues: v[2].map(v => astparser.parse(v)) };
    }
    deserializeProposition(v: SerilizedProposition): Proposition {
        return {
            value: astparser.parse(v[0]),
            from: v[1] ? this.deserializeDeductionStep(v[1]) : null
        };
    }
    serializeDeduction(deduction: Deduction): SerilizedDeduction {
        const value = astparser.stringifyTight(deduction.value);
        const steps = deduction.proof?.serialize ? deduction.proof.serialize() :
            (deduction.steps ?? deduction.proof?.load())?.map(s => this.serializeDeductionStep(s));
        // if fs has tempvars record, then serialize it
        return deduction.tempvars?.size ? [value, deduction.from, steps, Array.from(deduction.tempvars)] : [value, deduction.from, steps];
    }

    // 26-3-30: bug fix: rule "<.a1_n" not exist, use ":c{rec},.cs" instead

    private fixbug260330_(num: number) {
        return num === 3 ? ":ca1,.cs" : (":c" + this.fixbug260330_(num - 1) + ",.cs");
    }
    private fixbug260330(s: string) {
        const num = Number(s.match(/>\.a1\_([1-9][0-9]*)$/)[1]);
        return s.replace(/>\.a1\_([1-9][0-9]*)$/, this.fixbug260330_(num));
    }
    // rule :.=t is invalid but can be generated   ==convert it to==>   :.=t,.=t
    // use a wrong version parser to generate 
    bug260616fixer = new RuleParser;
    ruleparser = new RuleParser;
    private fixbug260616(s: string) {
        if (s.split(":").length > s.split(",").length || s.split(":").length < s.split(",").length) {
            try {
                this.ruleparser.parse(s);
            } catch (e) {
                return this.bug260616fixer.stringify(this.bug260616fixer.parse(s));
            }
            return s;
        }
        return s;
    }
    private assert = new AssertionSystem;
    deserializeDeduction(name: string, fs: FormalSystem, sd: SerilizedDeduction) {
        // deserialized data is reliable, no need to regen tempvars

        // fix bugs for nested #nf funcs 26-7-5
        const val = astparser.parse(sd[0]);
        try{ this.assert.expand(val, false); }catch(e){}

        const tempvars = sd[3] ? new Set(sd[3]) : new Set<string>();
        if (sd[2] == null) {
            fs.addDeduction(name, val, sd[1], undefined, tempvars);
            // Imported rules are already trusted by this format (as before).
            fs.deductions[name].liftable = name === "mp" || !fs.deductions[name].conditions.length;
        } else {
            // Copy the compact source so later caller mutation cannot change a rule.
            // Migrate rule names now; parse replacement ASTs only when this body is used.
            const source = sd[2].map(e => [
                e[0].includes(">.a1_") ? this.fixbug260330(e[0]) : e[0].includes(":") ? this.fixbug260616(e[0]) : e[0],
                [...e[1]], [...e[2]]
            ] as SerilizedDeductionStep);
            fs.addLazyDeduction(name, val, sd[1], {
                length: source.length,
                dependencies: source.map(e => e[0]),
                load: () => source.map(e => this.deserializeDeductionStep(e)),
                serialize: () => source.map(e => [e[0], [...e[1]], [...e[2]]])
            }, tempvars, true);
        }
    }
    serialize(gui: FSGui) {
        const fs = gui.formalSystem;
        const dlist = gui.deductions;
        const userD = {};
        for (const [n, d] of Object.entries(fs.deductions)) {
            // save a..x
            if (!d.from.endsWith("*") && !n.endsWith("x")) continue;
            if (n.startsWith("c") || n.startsWith("<") || n.startsWith(">") || n.startsWith("v") || n.startsWith("u") || n.startsWith("e") || n.startsWith(".")) {
                continue;
            }
            userD[n] = this.serializeDeduction(d);
        }
        const props = gui.getProps();
        return JSON.stringify([
            Array.from(fs.consts), Array.from(fs.fns), Array.from(fs.verbs), [[/* todo metamacro */], ...gui.metarules], userD, dlist, props.map(s => this.serializeProposition(s))
        ]);
    }
    deserializeArr(fs: FormalSystem, arr: any[]) {
        // 
        if (arr.length < 7) arr.splice(2, 0, [], []);
        const [arrC, arrFn, arrVb, arrM, dictD, arrD, arrP] = arr;
        for (const v of arrC) {
            fs.consts.add(v);
        }
        for (const v of arrFn) {
            fs.fns.add(v);
        }
        for (const v of arrVb) {
            fs.verbs.add(v);
        }
        for (const [k, v] of Object.entries(dictD)) {
            if ((v as any[]).length) this.deserializeDeduction(k, fs, v as SerilizedDeduction);
        }
        if (arrP)
            for (const v of arrP) {
                fs.propositions.push(this.deserializeProposition(v));
            }
        return { fs, arrD, arrM };
    }
    deserializeMetaMacro(gui: FSGui, arr: any) {
        // todo
        gui.formalSystem.metaMacro = {};
    }
    deserialize(gui: FSGui, str: string) {
        const skipRendering = gui.skipRendering;
        gui.skipRendering = true;
        const fsArrD = initFormalSystem(this.creative);
        const fsdata = this.deserializeArr(fsArrD.fs, JSON.parse(str));
        const savedMetarules = gui.formalSystem.fastmetarules;
        gui.formalSystem = fsdata.fs;
        gui.formalSystem.fastmetarules = savedMetarules;
        gui.deductions = fsdata.arrD;

        // 25-11-25: bug fix player's progress
        if (gui.deductions.includes("apn3") && !gui.deductions.includes("apn4") && !gui.deductions.includes("apn5")) {
            gui.deductions.push("apn4", "apn5");
        }

        if (fsdata.arrM[0]) {
            gui.metarules = Array.from(new Set(fsdata.arrM.slice(1)));
            this.deserializeMetaMacro(gui, fsdata.arrM[0]);
        }
        gui.skipRendering = skipRendering;
        gui.updatePropositionList(true);
        gui.updateDeductionList();
        gui.updateMetaRuleList(true);
        const folderProblems = gui.checkDeductionFolders();
        if (folderProblems.length) {
            console.warn("Inconsistent rule folders:", folderProblems);
            gui.hintText.innerText = TR("推理规则文件夹的条目数不一致，列表可能显示错乱：") + folderProblems.join(", ");
        }
    }


}
