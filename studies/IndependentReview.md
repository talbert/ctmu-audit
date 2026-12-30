# Independent review of C2 and C3

**C2 fails under the tested reading of stability and composition. C3 establishes a conditional result.** If explanatory reduction stops at a theory with no deeper support, the progress premise makes that theory self-explanatory. The existence of such a stopping point needs a separate argument.

## C2 · What does a stable distinction establish?

The [2002 paper, pp. 16–21 and note 33 on p. 55][ctmu] gives a stronger argument than a rule about what counts as internal. Recognition requires lasting distinctions, which Langan traces to terms that determine one another within a common syntax. The Metaphysical Autology Principle (MAP) explicitly includes explanatory completeness. Testing whether the earlier conditions justify that clause requires leaving it out of the premises.

**The strongest objection to this test** is that it separates identification from explanation. [Langan 2017, pp. 319, 321–322 and 325–327][intro] expressly treats algebraic closure as insufficient. He describes explanation as identifying a prior reason, then equates explanation with identification for a system satisfying his stronger condition of *inductive idempotence*. If a rule that uniquely determines a feature counts as explaining it, mutual definition can do real explanatory work. The scope of that result matters.

Consider two systems with Boolean variables. Each replaces both variables simultaneously.

| Update rule | Unique fixed point | Steps to reach it from 00, 01, 10, 11 |
| --- | --- | --- |
| A(x,y) = (x ∨ ¬y, ¬(x ∨ y)) | 10 | 2, 3, 0, 1 |
| B(x,y) = (x ∨ y, ¬(x ∨ y)) | 10 | 2, 1, 0, 1 |

Each output genuinely depends on both inputs. Each rule determines the stable distinction completely. The rules differ even after renaming states, since their longest settling times differ. Their shared properties therefore settle what the stable values are while leaving open which rule operates. The question of why this particular system exists, raised on p. 21, goes further still. This example tests what those shared conditions determine. Other grounds, including the selection process proposed on pp. 35–38, require separate evaluation.

### A direct countermodel

Take the two rules as the available alternatives. Count a numerical or structural answer as established from the common information exactly when both cases agree. This generous criterion credits simple determination as explanation. Treat all four questions as essential and meaningful for this test.

| Question | Common answer |
| --- | --- |
| 0. Which pair is stable? | 10 |
| 1. What is its first coordinate? | 1 |
| 2. Which rule operates? | Undetermined |
| 3. How many steps can convergence take at most under the actual rule? | Undetermined |

**Composition** transfers an answer from one question to another along a licensed link. Here 0 → 1 extracts a coordinate and 2 ↔ 3 holds because each rule has a distinct maximum time. The second pair lacks an initial answer.

The solver credits three internal grounds, including the whole network, with every common answer. They define one another. A fourth description is excluded. This classification is stable at two times, each question has an internal subject, and all influences and explanations are internal. Thus composition and mutual definition coexist with a gap. This result concerns derivation from shared conditions. It leaves room for a further principle selecting one rule.

**What would suffice?** Every question reachable by finitely many links from an answered question has an answer, by induction on path length. Requiring all questions to be reachable restores completeness. Since a zero-step path counts, completeness itself supplies this coverage. With composition fixed the two conditions are equivalent.

A more informative sufficient condition gives some questions independently verified answers. Each remaining question must have a predecessor along a licensed step, with a strictly smaller natural-number rank. Composition then propagates answers by induction on rank. The finite tests admit gaps if any one of verification, predecessor existence, licensing, rank decrease or composition is dropped. This proposal would require an actual ranking and justification of the initial answers.

## C3 · An endpoint, a network or a fixed point?

[Pages 32–33 of the 2002 paper][regress] require deeper support for every theory that fails to explain itself. Page 33 places a limit at loss of intelligibility. Page 51 separately rejects an open *causal* regress as incompatible with stable syntax.

**Strict reduction.** Let theory m support n whenever m > n on the natural numbers. No theory explains itself. Every theory has deeper support under a single invariant rule. Even an intelligibility measure of 1 + 1/(n+1) decreases strictly toward a floor of 1 without reaching it. A limit alone does not prove termination. Adding a self-explanatory bottom theory supporting every number gives every theory a path to an endpoint while preserving an infinite path. Well-foundedness would rule that path out. Langan could count the common rule itself as a deeper theory, which requires a bridge from representing the sequence to explaining it.

**Mutual support.** A three-cycle satisfies progress with no self-explanatory individual. This tests dependence without strict priority. In any nonempty finite network where every node receives support, grouping mutually reachable nodes produces an acyclic graph. A group with no incoming edges exists, so each member receives support from within. This establishes a legitimate sense of collective closure. Why the group itself exists remains a separate question.

**The whole as a fixed point.** The [2018 argument on p. 225][meta] excludes outside dependencies. The 2017 equation E(L) = L requires the explanatory operation to return the whole L. Even a total internal map satisfying E(E(x)) = E(x) can send both L and a proper part to that part. If L is the only eligible global explanation and E returns an eligible one, the equation follows. Both eligibility and existence need defense.

## Reproduction

Run `python challenge.py` with `z3-solver==5.5.0.0`. Tested with Python 3.12.16 and Z3 5.5.0. The script checks premises alone, then with the target and its negation, on four grounds and four questions for C2 and three theories for the C3 graph tests. It enumerates the Boolean updates directly. A finite counterexample defeats the corresponding universal implication. An unsatisfiable bounded query alone supplies no unrestricted proof. The examples test the stated interpretations, leaving the complete CTMU open.

[ctmu]: https://static1.squarespace.com/static/66e849ec2d805d56b4474766/t/686401ec8b43af2224061ec7/1751384571810/Langan-Cognitive-Theoretic%2BModel%2Bof%2Bthe%2BUniverse%2B-%2BA%2BNew%2BKind%2Bof%2BReality%2BTheory.pdf#page=21
[regress]: https://static1.squarespace.com/static/66e849ec2d805d56b4474766/t/686401ec8b43af2224061ec7/1751384571810/Langan-Cognitive-Theoretic%2BModel%2Bof%2Bthe%2BUniverse%2B-%2BA%2BNew%2BKind%2Bof%2BReality%2BTheory.pdf#page=32
[intro]: https://cosmosandhistory.org/index.php/journal/article/download/618/1040/2741#page=9
[meta]: https://cosmosandhistory.org/index.php/journal/article/download/740/1214/3174#page=19
