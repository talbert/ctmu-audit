# Continuing the CTMU audit

Start with [GOALS.md](GOALS.md). It defines the questions the audit is trying to settle and the evidence that could change each assessment. Use [README.md](README.md) for completed phases and [PHASE_TEMPLATE.md](PHASE_TEMPLATE.md) to organize a new study. The original queue in baseline/initial-queue.md is historical.

## Before starting a phase

Name a sourced claim and explain how each possible outcome could change the current verdict. If the work only extends an example, identify the missing connection to the theory before expanding the model. Keep exploratory results separate. Return to the central question of explanatory adequacy when a proposed extension has no bearing on a source claim.

Read the relevant source notes and prior study. Reproduce the baseline with `python verify.py` using the setup in the README. Choose tools for the inference under test. The verification log identifies which tools ran. Isabelle/HOL, Alloy, TLA+, clingo and probabilistic model checkers remain options for independent work. Distinguish external references from tools run on this repository.

## Proposed next investigation after phase 20

[Phase 20](studies/Existence.md) combined the strongest concessions across phases 10 and 15–19. Strong MAP includes explanatory coverage. Under fixed monotone dependencies, the availability of a complete circular answer does not force it. Reopen this argument for a new independent route from the operative medium to an adequate reason for its existence, or a specific defense of why the largest supported set of answers is correct. Stop adding examples of unsupported cycles.

Return to [C4](studies/Analyst.md). **When Langan calls the whole conscious, which properties does he derive, and which does he take from the reality of our own experience?** Compare [2002, pp. 41, 48 and note 44 on p. 56](https://static1.squarespace.com/static/66e849ec2d805d56b4474766/t/686401ec8b43af2224061ec7/1751384571810/Langan-Cognitive-Theoretic%2BModel%2Bof%2Bthe%2BUniverse%2B-%2BA%2BNew%2BKind%2Bof%2BReality%2BTheory.pdf#page=56), [2017, pp. 326–327](https://cosmosandhistory.org/index.php/journal/article/download/618/1040/2741#page=14), [2020, p. 473 and pp. 483–485](https://cosmosandhistory.org/index.php/journal/article/download/867/1477/3748#page=8) and the interview at [52:05–53:27](https://www.youtube.com/watch?v=N-bRM1kYuNA&t=3125s), [2:37:04–2:37:32](https://www.youtube.com/watch?v=N-bRM1kYuNA&t=9424s) and [3:18:14–3:19:37](https://www.youtube.com/watch?v=N-bRM1kYuNA&t=11894s).

Grant real local subjects and the proposed operator hierarchy. Separate generic recognition, a common self-model, access through local subjects and the unity of a felt perspective. Check the direction of inheritance. If experience of the whole is primitive and local subjects inherit it, assess that argument on its stated terms. Compare [Unity.lean](studies/Unity.lean) and [Phase 18](studies/Life.md). Avoid repeating the free-predicate test or treating a consistent joint description as a subject. Only add a formal test if the author supplies a substantive link or a rival reading changes the verdict. A source review can suffice.

Reopen [phase 14](studies/Participation.md) only for a distinguishing prediction. Consider probabilistic model checking only when a specified law and calculation warrant it.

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
