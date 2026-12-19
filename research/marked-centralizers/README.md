# Common and individual centralizers

A locally finite group can have a finite marked subgroup with a finite
common centralizer even when every element of that subgroup has an
infinite centralizer.

Let D be the subgroup of sequences in the symmetric group on three
letters whose signs agree at every coordinate. A three-cycle at just
one coordinate gives infinitely many elements of D. The constant
transposition t has centralizer {1, t} in D. Each commuting coordinate
is either the identity or the transposition, and their signs determine
which one can occur.

In the product of three copies of D, mark the Klein four subgroup with
nonidentity elements (t, 1, t), (1, t, t) and (t, t, 1). Its common
centralizer is {1, t} cubed. Every marked element has an identity
coordinate, so its centralizer contains an entire copy of D. For local
finiteness, a finite set of generating sequences gives only finitely
many coordinate patterns. Every word in those sequences has equal
values at coordinates with the same pattern.

The example uses a direct product. The frozen question assumes
simplicity, and linearity under its hypotheses remains open.
[Frozen target](https://github.com/lean4human/L4H-20261217-142419-2F23-FiniteSubgroupCentralizerLinearity/blob/3d870d56e85fb9d1f01e47e1e6bf02daa913a499/lean/targets/proposition/Target.lean)

To replay, use Lean 4.35.0 with Mathlib revision
`56a005855ea17e0b0958f73ec801ae140b0a1679`. Put the frozen
`Target.lean` and `MarkedCentralizers.lean` in a working directory on
`LEAN_PATH`.

~~~sh
lean --trust=0 -DwarningAsError=true -o Target.olean Target.lean
lean --trust=0 -DwarningAsError=true MarkedCentralizers.lean
~~~

The axiom audit lists `propext`, `Classical.choice` and `Quot.sound`.
Original code and explanation are available under CC BY 4.0.
