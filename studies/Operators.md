# How much follows from a self-model?

## Shared descriptions and global coherence

The 2002 paper on pp. 22–24 connects the Mind Equals Reality Principle and Multiplex Unity. Its two directions of containment can be tested without treating them as the same set-membership relation. In [Unity.lean](Unity.lean) a description applies to every part in a collection if and only if each rule of the description belongs to the properties shared by that collection. Enlarging the collection can only reduce its shared properties. This is a precise fragment of the proposed duality, leaving the full ontology of infocognition open.

A stronger test interprets local descriptions as constraints. Every pair of the rules x ≠ y, y ≠ z and z ≠ x admits a Boolean solution. The three together do not. Pairwise solvability can use different witnesses for different pairs. If each local observer instead supplies one fixed assignment and all these assignments agree on their overlaps, Lean proves that they fit one global assignment. This is a positive consistency result. The missing issue is why observers must already satisfy that stronger condition. Assuming a single shared realization makes agreement automatic.

## From exact representation to access

[SelfModel.lean](SelfModel.lean) compares a display state with its code. A decoder recovers the state and a processor advances the code consistently with the state update. Lean proves exact simulation over any finite sequence of actions. It is possible to assign each current-state predicate a corresponding predicate on codes precisely when the encoding distinguishes all states. This is about mathematical representation. The predicates may be noncomputable. A system still needs a way to use them.

The distinction matters in a two-bit example. A display (x,y) becomes the code (y,x). A restricted instantaneous test can see only the first code bit, so it cannot always say what x is. In one machine a swap and a second look recover both bits. In another, any sequence of commands leaves the visible bit unchanged. States differing only in x then remain indistinguishable to those tests despite exact encoding. The restriction concerns the reader, not what an external theorist can decode.

An autonomous variant tests the modeling and display stages of [Reality Self-Simulation, pp. 473–474](https://cosmosandhistory.org/index.php/journal/article/download/867/1477/3748#page=8). It selects a command from the code, updates the code, and decodes the forecast to generate the next display. Holding the original state fixed and changing the command changes the result. This simple policy settles after one step. We stipulate the implementation. An abstract commuting equation alone does not establish physical execution or explain the origin of its rules.

The two local units read the two coordinates. Together they distinguish every state. The same structure admits both an experience predicate applying to the two local units alone and one applying to the whole as well. This just diagnoses the absence of a rule tying these structural properties to a single subject. If generic consciousness means exactly a suitable self-modeling capacity, the definitional implication stands. Having a felt perspective is a separate interpretation whose sufficiency conditions must be defended.

## Power and authorship

The coupled transition either swaps both coordinates or swaps and negates both. Either coordinate, considered alone, can reach either value. Starting with equal bits, no finite plan produces unequal bits. Another system with the identical code can set both bits independently. These facts separate self-description and component control from arbitrary joint reachability under fixed rules.

[Langan’s FAQ 89](https://megafoundation.substack.com/p/faqs-about-reality-chris-langans) allows self-imposed limitations. His [2020 discussion on p. 485](https://cosmosandhistory.org/index.php/journal/article/download/867/1477/3748#page=20) also restricts generation to supported configurations. Our reachability criterion is a comparison. To evaluate his own criterion, establish how the operator is responsible for its limiting rules. A machine that selects an action from a fixed menu has not thereby authored the menu.

## Does the definition of God produce a witness?

[FAQ 95](https://megafoundation.substack.com/p/faqs-about-reality-chris-langans) and [2017, pp. 321–322, E.2](https://cosmosandhistory.org/index.php/journal/article/download/618/1040/2741#page=10) motivate a test of two functions on candidates. C gives the containing context. E selects an explanatory basis. A candidate y qualifies as ultimate on this reading when C(y) = y and E(y) = y. Taking E as total already grants a selected explanatory output everywhere. The model omits the full trialic identification of language, operation and operand.

1. If L is the unique fixed point of C, the existence of any qualifying y is equivalent to E(L) = L. Any witness must be L. Conversely, L itself works if E fixes it.
2. A function is idempotent when a second application never changes the first result. E can be idempotent while mapping everything, including the whole, to a proper part. [Distinctions.lean](Distinctions.lean) verifies this even with no gaps, verified paths and sound transfers. The model stipulates which grounds are adequate.
3. A proposed repair works in general. On a nonempty domain, if both functions are idempotent and commute, C(E(x)) is a common fixed point for any starting x. But if C has just the one fixed point L, its idempotence forces C(x) = L for every x. Commutation then reduces exactly to E(L) = L. This is our proposed repair, never a claim that Langan uses this algebra.
4. A selected basis need not exhaust every possible basis. If several explanations qualify, one selected part by itself does not exclude the whole. A unique or exhaustive account of adequacy is needed. Nor does a formal witness for the two equations settle the further theological interpretation.

See [Ultimate.lean](Ultimate.lean) for both implications, and [Analyst.md](Analyst.md) for the source argument. Logical equivalence with a premise identifies where to ask for reasons. It cannot decide whether independent reasons exist.
