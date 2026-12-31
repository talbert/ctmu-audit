# Continuing the CTMU audit

Start with [GOALS.md](GOALS.md). It defines the questions the audit is trying to settle and the evidence that could change each assessment. Use [README.md](README.md) for completed phases and [PHASE_TEMPLATE.md](PHASE_TEMPLATE.md) to organize a new study. The original queue in baseline/initial-queue.md is historical.

## Before starting a phase

Name a sourced claim and explain how each possible outcome could change the current verdict. If the work only extends an example, identify the missing connection to the theory before expanding the model. Keep exploratory results separate. Return to the central question of explanatory adequacy when a proposed extension has no bearing on a source claim.

Read the relevant source notes and prior study. Reproduce the baseline with `python verify.py` using the setup in the README. Choose tools for the inference under test. The verification log identifies which tools ran. Isabelle/HOL, Alloy, TLA+, clingo and probabilistic model checkers remain options for independent work. Distinguish external references from tools run on this repository.

## Proposed next investigation after phase 14

[Phase 14](studies/Participation.md) found no distinctive prediction in the cited passages for the spin protocols tested. Stop extending the observer examples unless a source constrains a physical intervention or record. Reconsider PRISM or Storm if a specific probability or transition law can distinguish the alternatives and the calculation warrants it.

Return to [explanatory adequacy](studies/Explanation.md) and [the primary passages](studies/ExplanationSources.md). Can an argument that every intelligible denial depends on shared rules justify the claim that reality explains its own existence? Start with the 2017 paper, pp. 321–322 (E.2) and pp. 324–327 (E.4–E.6), and the 2002 paper, pp. 20–21 and 55, notes 33 and 35. Check the interview at 1:42:55–1:43:12 against the papers.

Separate the necessity of some rules for making a denial, the necessity of the particular structure Langan proposes and the adequacy of that structure as an explanation. Preserve the change in the meaning of L between E.2 and E.4. Look for an independently defended step that excludes an intelligible system with an unexplained fact. If a proposed premise already demands an answer to every essential question, compare it with the target before extending the formal model. State how any new result would go beyond phases 2 and 10.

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
