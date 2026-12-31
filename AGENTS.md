# Continuing the CTMU audit

Start with [GOALS.md](GOALS.md). It defines the questions the audit is trying to settle and the evidence that could change each assessment. Use [README.md](README.md) for completed phases and [PHASE_TEMPLATE.md](PHASE_TEMPLATE.md) to organize a new study. The original queue in baseline/initial-queue.md is historical.

## Before starting a phase

Name a sourced claim and explain how each possible outcome could change the current verdict. If the work only extends an example, identify the missing connection to the theory before expanding the model. Keep exploratory results separate. Return to the central question of explanatory adequacy when a proposed extension has no bearing on a source claim.

Read the relevant source notes and prior study. Reproduce the baseline with `python verify.py` using the setup in the README. Choose tools for the inference under test. The verification log identifies which tools ran. Isabelle/HOL, Alloy, TLA+, clingo and probabilistic model checkers remain options for independent work. Distinguish external references from tools run on this repository.

## Proposed next investigation after phase 16

[Phase 16](studies/Selection.md) found that under closure, the claim that passivity requires an outside selector already commits one to internal selection. Excluding gaps and endless changes yields a self-causing item under one interpretation. Neither that result nor shared priority identifies the selecting act with the whole. Do not extend the generation graphs unless a source links reach to production of the system and laws.

Investigate whether intrinsic utility can explain why self-configuration occurs. Start with Langan’s [*Cheating the Millennium*](https://megafoundation.substack.com/p/cheating-the-millennium-the-mounting), *The Utility (Selection) Problem* and notes 29, 31 and 32 in the 2025 republication. Compare the 2002 paper pp. 35–38 and 44–46 and [the source notes](studies/TelicSources.md). Keep occurrence, choice among possible forms and subsequent adaptation separate.

Can the stated goal or criterion rule out any otherwise admissible outcome independently of what obtains? Can it favor any actualization over none, and does the source even treat nonactualization as an available option? Give the functional reading of purpose a fair test without assuming human preferences. Distinguish a scale specified independently, a scale jointly constrained with the outcome and a scale assigned after the fact.

[Phase 11](studies/Telic.md) supplied a fit measure and studied the recovery of a generating rule. Avoid another arbitrary scoring experiment. If the source supplies no restrictions that could distinguish the readings, record the missing premise and stop. Keep [phase 14](studies/Participation.md) closed unless a source distinguishes physical predictions. Reconsider PRISM or Storm only when concrete probabilistic assumptions and the calculation warrant it.

## Work allocation

- The librarian checks primary texts, dates and stronger formulations. Keep firsthand evidence separate from later reports.
- The analyst states the best case, scope, rival readings and what would count against each reading.
- The formal logician writes a typed reconstruction with explicit premises and a positive result wherever possible.
- The implementation role builds executable finite witnesses, alternative readings and a reproducible runner.
- The independent reviewer drops each premise, probes consistency and tries the converse. Flag assumptions equivalent to the target relative to the others.
- The principal investigator reconciles disagreements, reruns checks from a clean copy, and labels the result as conditional, refuted under a stated reading, underdefined or empirically open.

When concurrency is limited, rotate roles and preserve an independent review. Keep disagreement when it turns on a choice of definitions. Engineering tools test translations. Never infer metaphysical truth from a successful build. Preserve the original papers by reference and use precise locators. Document every model change with its motivation and scope.

## Before closing a phase

Have the independent reviewer check the formal premises against the primary passages as well as the proofs. Report the four judgments in GOALS.md separately. State which earlier conclusion changed and why, or say explicitly that the verdict is unchanged.

Update the README phase index, relevant goal entries, source locators and this handoff. Keep code under MIT and original prose under CC BY-SA 4.0. For research changes, update the runner and log as needed. Refresh SHA256SUMS for tracked files except itself. Replay from a clean archive, compare the log and verify the published GitHub files against the tested tree.
