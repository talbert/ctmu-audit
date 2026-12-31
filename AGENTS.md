# Continuing the CTMU audit

Start with [GOALS.md](GOALS.md). It defines the questions the audit is trying to settle and the evidence that could change each assessment. Use [README.md](README.md) for completed phases and [PHASE_TEMPLATE.md](PHASE_TEMPLATE.md) to organize a new study. The original queue in baseline/initial-queue.md is historical.

## Before starting a phase

Name a sourced claim and explain how each possible outcome could change the current verdict. If the work only extends an example, identify the missing connection to the theory before expanding the model. Keep exploratory results separate. Return to the central question of explanatory adequacy when a proposed extension has no bearing on a source claim.

Read the relevant source notes and prior study. Reproduce the baseline with `python verify.py` using the setup in the README. Choose tools for the inference under test. The verification log identifies which tools ran. Isabelle/HOL, Alloy, TLA+, clingo and probabilistic model checkers remain options for independent work. Distinguish external references from tools run on this repository.

## Proposed next investigation after phase 21

[Phase 21](studies/Perspective.md) grants real subjects, a global operator and even faithful access to distinguishing local contents. A common grammar need not grant everyone the same information. Do not add more partitions. Reopen the one-subject argument if an independent account of experiential identity can be found. Check the distinction between a logical correlate and a quality in the attributed [exchange on pp. 284–285](https://chrislangan.ai/wp-content/uploads/2026/07/the-portable-chris-langan.pdf#page=284).

**Does self-reading require knowing a free choice before the agent decides?** [2002, p. 38](https://static1.squarespace.com/static/66e849ec2d805d56b4474766/t/686401ec8b43af2224061ec7/1751384571810/Langan-Cognitive-Theoretic%2BModel%2Bof%2Bthe%2BUniverse%2B-%2BA%2BNew%2BKind%2Bof%2BReality%2BTheory.pdf#page=38) associates self-reading with omniscience. Compare [the interview at 50:43–53:27](https://www.youtube.com/watch?v=N-bRM1kYuNA&t=3043s) on prediction, seeing through local eyes and waiting for a decision, [24:11–25:21](https://www.youtube.com/watch?v=N-bRM1kYuNA&t=1451s) on metasimultaneity and [1:12:23–1:12:41](https://www.youtube.com/watch?v=N-bRM1kYuNA&t=4343s) on timelessness. Seek a direct account of what can be read and when. Check [2020, pp. 483–485](https://cosmosandhistory.org/index.php/journal/article/download/867/1477/3748#page=18), [Phase 13](studies/Observability.md) and [Phase 19](studies/Invariance.md).

Distinguish access to a complete history, access at a stage and causal determination. Do not impose a temporal perspective on the whole unless the source warrants it. Separate a predictor inside the history from an atemporal description. Test whether the stronger reading follows or is needed for the explanation. A source review can suffice if no new implication is defended.

[Phase 20](studies/Existence.md) leaves open an independent route from the operative medium to an adequate reason for its existence, or a specific defense of why the largest supported set of answers is correct. Stop adding examples of unsupported cycles.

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
