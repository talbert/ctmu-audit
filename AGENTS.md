# Continuing the CTMU audit

Start with [GOALS.md](GOALS.md). It defines the questions the audit is trying to settle and the evidence that could change each assessment. Use [README.md](README.md) for completed phases and [PHASE_TEMPLATE.md](PHASE_TEMPLATE.md) to organize a new study. The original queue in baseline/initial-queue.md is historical.

## Before starting a phase

Name a sourced claim and explain how each possible outcome could change the current verdict. If the work only extends an example, identify the missing connection to the theory before expanding the model. Keep exploratory results separate. Return to the central question of explanatory adequacy when a proposed extension has no bearing on a source claim.

Read the relevant source notes and prior study. Reproduce the baseline with `python verify.py` using the setup in the README. Choose tools for the inference under test. The verification log identifies which tools ran. Isabelle/HOL, Alloy, TLA+, clingo and probabilistic model checkers remain options for independent work. Distinguish external references from tools run on this repository.

## Proposed next investigation after phase 29

**Stop here unless new evidence changes the question.** [Phase 29](studies/Compensation.md) gives the exact condition for preserving attainable goals even when the rest of reality responds differently to each act. If a best outcome is attained, mutual coverage is equivalent to every act allowing a best outcome. A guaranteed floor permits loss. Restoring a sum can leave an individual permanently worse off.

**Highest-value question.** What is the baseline for a necessary net loss in [the wealth example, printed p. 66](https://ndl.ethernet.edu.et/bitstream/123456789/14086/1/208.Christopher%20Michael%20Langan.pdf#page=76)? Look for a comparison between complete histories including all compensatory responses, versus a cost assessed at the point of action. Compare [the attributed account of compensation, PDF p. 184](https://chrislangan.ai/wp-content/uploads/2026/07/the-portable-chris-langan.pdf#page=184). The original exchange remains unverified. Without a defended comparison, more utility scales cannot answer this. Keep an optimum within changed constraints separate from the opportunity that was lost.

[Phase 28](studies/Contrast.md) grants strict reasons for all proper parts given the rest. They leave the entire contrast open even with one common ranking. Reopen only for a reason why one unresolved contrast would destroy identity, or a source imposing a stronger obligation on contingent acts.

[Phase 27](studies/Reflection.md) distinguishes comprehensiveness, complete state knowledge, internal certification and eventual accuracy. Reopen only if a source fixes which questions require which form of answer. Avoid more liar variants.

[Phase 26](studies/Enforcement.md) shows exactly when independent checks suffice and what a shared record can buy. Some tasks require coordination. A common record can contain the entire solution. The existence of one agent influencing all its suppliers remains a separate premise. Reopen only for an argument making that agency necessary.

[Phase 25](studies/Boundaries.md) distinguishes recurring rules from recurring causes. If one causal individual influences all others and itself has a cause, it lies on a causal loop.

[Phase 24](studies/Value.md) grants internal evaluation and distinguishes order among events from a cause for the process existing. More rankings cannot supply that cause.

[Phase 23](studies/Authorship.md) grants a working veto. The source allows personal and global agency jointly, while authorship of the goal remains open. The replacement test depends on severable mechanisms. Reopen only for an independent account of direction or a justified way to vary the higher instruction. [Phase 22](studies/Foreknowledge.md) already tested a hidden record of a decision.

[Phase 21](studies/Perspective.md) leaves one felt subject open. Reopen for an independent criterion of experiential identity. Do not add more partitions.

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
