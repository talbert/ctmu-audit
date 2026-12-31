# Continuing the CTMU audit

Start with [GOALS.md](GOALS.md). It defines the questions the audit is trying to settle and the evidence that could change each assessment. Use [README.md](README.md) for completed phases and [PHASE_TEMPLATE.md](PHASE_TEMPLATE.md) to organize a new study. The original queue in baseline/initial-queue.md is historical.

## Before starting a phase

Name a sourced claim and explain how each possible outcome could change the current verdict. If the work only extends an example, identify the missing connection to the theory before expanding the model. Keep exploratory results separate. Return to the central question of explanatory adequacy when a proposed extension has no bearing on a source claim.

Read the relevant source notes and prior study. Reproduce the baseline with `python verify.py` using the setup in the README. Choose tools for the inference under test. The verification log identifies which tools ran. Isabelle/HOL, Alloy, TLA+, clingo and probabilistic model checkers remain options for independent work. Distinguish external references from tools run on this repository.

## Proposed next investigation after phase 17

[Phase 17](studies/Utility.md) found that ranking possible forms leaves open whether any form is realized. Internal standards can constrain outcomes. The passages checked give no independent guarantee of activity from utility. Keep [phase 16](studies/Selection.md) in view when an argument invokes closure.

Test a narrower implication. Suppose reality exists and has value. Must it contain life or secondary agents? In [the interview, 1:02:32–1:03:55](https://www.youtube.com/watch?v=N-bRM1kYuNA&t=3752s), Langan appeals to the value that agents derive from reality. Check what kind of necessity he claims. Compare [3:18:14–3:19:37](https://www.youtube.com/watch?v=N-bRM1kYuNA&t=11894s) on generic consciousness and self-modeling, and [The Utility (Selection) Problem](https://megafoundation.substack.com/p/cheating-the-millennium-the-mounting) on coherent syntax and states, apples and inert objects. Check the [compiled *CTMU and God*, PDF pp. 185–186](https://chrislangan.ai/wp-content/uploads/2026/07/the-portable-chris-langan.pdf#page=185) on sensors and intelligent life. Look for the strongest published argument, including the role of local agents in completing causation. Use [the earlier source notes](studies/TelicSources.md) and [consciousness analysis](studies/Analyst.md).

Separate a sufficient source of value from a necessary beneficiary. Distinguish minimal recognition, an agent, a living organism and a universe capable of life. Seek an independently defended link before adding a formal model. If the only premise requiring agents restates the target, document that dependence and stop. A logical need for agents would leave the biological origin of life to be explained.

Avoid further ranking or generation examples unless a source changes a premise. Reopen [phase 14](studies/Participation.md) only if a source supplies a distinguishing prediction. Reconsider PRISM or Storm only if there are probabilities and a concrete calculation that warrant them.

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
