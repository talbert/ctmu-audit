# Continuing the CTMU audit

Start with [GOALS.md](GOALS.md). It defines the questions the audit is trying to settle and the evidence that could change each assessment. Use [README.md](README.md) for completed phases and [PHASE_TEMPLATE.md](PHASE_TEMPLATE.md) to organize a new study. The original queue in baseline/initial-queue.md is historical.

## Before starting a phase

Name a sourced claim and explain how each possible outcome could change the current verdict. If the work only extends an example, identify the missing connection to the theory before expanding the model. Keep exploratory results separate. Return to the central question of explanatory adequacy when a proposed extension has no bearing on a source claim.

Read the relevant source notes and prior study. Reproduce the baseline with `python verify.py` using the setup in the README. Choose tools for the inference under test. The verification log identifies which tools ran. Isabelle/HOL, Alloy, TLA+, clingo and probabilistic model checkers remain options for independent work. Distinguish external references from tools run on this repository.

## Proposed next investigation after phase 19

[Phase 19](studies/Invariance.md) closes the current symmetry investigation. Invariance of the primary description alone leaves open whether global and elementary information together determine a result. The [2020 paper, p. 485](https://cosmosandhistory.org/index.php/journal/article/download/867/1477/3748#page=20) gives the strongest direct premise if its possible next states differ at fixed inputs even after all feedback. Grant that reading for the next investigation. Under [Phase 18’s assumptions](studies/Life.md) we can then require a secondary distinction. A record can supply one. The argument for intelligent agency remains separate.

Return to [self-explanation](studies/ExplanationSources.md). **Even granting a world that selects among genuine alternatives through internal agents, what independently requires an adequate reason why that world exists at all?** Reconstruct the strongest cumulative argument using compatible readings across [10](studies/Explanation.md), [15](studies/Denial.md), [16](studies/Selection.md), [17](studies/Utility.md), [18](studies/Life.md) and [19](studies/Invariance.md). Start with the 2002 MAP and notes 33 and 35, 2017 E.2 and E.4–6, 2018 ARC and the interview at 1:03:24–1:03:55. The source notes link the passages. Track the referent of the whole and what counts as an answer at each step.

Try granting intelligible inquiry, closure, selection and internal resolution together while leaving existence unexplained. Identify the first sourced premise that would rule this out and check whether it has an independent defense. Separate the existence of some adequate answer from the claim that the answer must be the whole and from the equation E(L) = L. If the previous results already settle each compatible reading, consolidate the evidence and stop. Only add a model or proof to resolve a live disagreement.

Reopen symmetry for a specific sourced transformation or a new argument about complete inputs. Reopen [phase 14](studies/Participation.md) only for a distinguishing prediction, and consider probabilistic model checking only when a specified probability law and calculation warrant it.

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
