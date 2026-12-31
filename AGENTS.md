# Continuing the CTMU audit

Start with [GOALS.md](GOALS.md). It defines the questions the audit is trying to settle and the evidence that could change each assessment. Use [README.md](README.md) for completed phases and [PHASE_TEMPLATE.md](PHASE_TEMPLATE.md) to organize a new study. The original queue in baseline/initial-queue.md is historical.

## Before starting a phase

Name a sourced claim and explain how each possible outcome could change the current verdict. If the work only extends an example, identify the missing connection to the theory before expanding the model. Keep exploratory results separate. Return to the central question of explanatory adequacy when a proposed extension has no bearing on a source claim.

Read the relevant source notes and prior study. Reproduce the baseline with `python verify.py` using the setup in the README. Choose tools for the inference under test. The verification log identifies which tools ran. Isabelle/HOL, Alloy, TLA+, clingo and probabilistic model checkers remain options for independent work. Distinguish external references from tools run on this repository.

## Proposed next investigation after phase 15

[Phase 15](studies/Denial.md) found that an act of denial can establish its own prerequisites. We found no independent step from using a rule to explaining its existence. A circular definition can determine a unique solution. Its success still depends on the equations and allowed alternatives.

Test the argument in the 2002 paper, p. 42, opening of *Introduction to SCSPL*. Langan explicitly argues that a passive reality would need an outside active principle. Why would the absence of an internal selector entail an external one? Compare pp. 35–38, 45–46 and p. 55 note 35, the [selection sources](studies/TelicSources.md), and the [interview at 1:08:28](https://www.youtube.com/watch?v=N-bRM1kYuNA&t=4108s).

Separate a distinction holding, someone recognizing it, an act selecting what exists, and that act being identical to reality. Ask whether an internally active system could discriminate possibilities while its own existence remains unselected. Check the strongest reading in which making the distinction constitutes existence. Locate the justification if every distinction must have a maker. Does it already require the selection it is meant to explain?

[Phase 11](studies/Telic.md) tested what follows once a generating operation is supplied. Go beyond it only if a source constrains why there must be such an operation or how its domain arises. If a further model merely changes sample functions, document the missing argument and stop. Keep the [phase 14](studies/Participation.md) measurement work closed unless a source distinguishes physical predictions. Reconsider PRISM or Storm only if precise probabilistic assumptions and the calculation warrant it.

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
