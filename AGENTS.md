# Continuing the CTMU audit

Start with [GOALS.md](GOALS.md). It defines the questions the audit is trying to settle and the evidence that could change each assessment. Use [README.md](README.md) for completed phases and [PHASE_TEMPLATE.md](PHASE_TEMPLATE.md) to organize a new study. The original queue in baseline/initial-queue.md is historical.

## Before starting a phase

Name a sourced claim and explain how each possible outcome could change the current verdict. If the work only extends an example, identify the missing connection to the theory before expanding the model. Keep exploratory results separate. Return to the central question of explanatory adequacy when a proposed extension has no bearing on a source claim.

Read the relevant source notes and prior study. Reproduce the baseline with `python verify.py` using the setup in the README. Choose tools for the inference under test. The verification log identifies which tools ran. Isabelle/HOL, Alloy, TLA+, clingo and probabilistic model checkers remain options for independent work. Distinguish external references from tools run on this repository.

## Proposed next investigation after phase 18

[Phase 18](studies/Life.md) found a conditional case for a secondary source of information. Grant adequate resolution and the three-level taxonomy. If global and elementary information together leave a result open and already capture their respective sources, an extra distinction must come from the secondary level. The test concerns informational sufficiency. A copy of the outcome would also pass. The argument for intelligent organisms requires more.

Investigate the step before that result. In [The Metaformal System, pp. 218–220](https://cosmosandhistory.org/index.php/journal/article/download/740/1214/3174#page=12), Langan connects primary invariance to underdetermination. What exactly stays fixed and what can vary? Does a symmetry force two admissible alternatives with identical primary AND tertiary inputs but distinct results? Check [Introduction to Quantum Metamechanics, pp. 282–284](https://cosmosandhistory.org/index.php/journal/article/download/788/1422/3615#page=18) and pp. 290–291. Give the strongest argument from the author's actual assumptions, including feedback across time.

Separate relabeling, invariance of laws, invariance of the full input and the availability of distinct outcomes. Compare [phase 10 on symmetry](studies/Explanation.md) and [phase 18's precise test](studies/CausalDeficit.lean). Avoid a new example unless it tests an independently motivated premise. If an extra distinction is needed, distinguish the source of a choice from a record of it. Do not infer a physical mechanism from information sufficiency.

When this line stops changing the verdict, return to the central question in [GOALS.md](GOALS.md). Reconstruct the strongest cumulative argument for self-explanation using compatible readings across phases 10 and 15–18. Track exactly where the premises acquire existential force. Reopen [phase 14](studies/Participation.md) only for a distinguishing prediction, and consider probabilistic model checking only when a specified probability law and calculation warrant it.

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
