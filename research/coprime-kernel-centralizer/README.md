# Lifting centralizers through finite kernels of order prime to p

Let $f\colon G\to Q$ be a surjective group homomorphism with finite kernel, and let $H\le G$ be a $p$-group. If $p$ does not divide $|\ker f|$, then

$$
f(C_G(H))=C_Q(f(H)).
$$

For $q\in C_Q(f(H))$, conjugation by $H$ acts on the fiber $f^{-1}(q)$. The fiber has $|\ker f|$ elements. Each nontrivial orbit has size a positive power of $p$. The orbit count therefore gives a fixed point, which is a lift of $q$ in $C_G(H)$. The corresponding Lean theorem also shows that finiteness of the upstairs centralizer implies finiteness of the downstairs centralizer.

For a Kegel sequence $(G_i,M_i)$ and a fixed finite $p$-subgroup $H$ of its union, suppose $H\le G_i$ and $p\nmid |M_i|$ on a subsequence. Every element centralizing the image of $H$ in $G_i/M_i$ then has a representative in $C_{G_i}(H)$. Thus if the orders of those quotient centralizers are unbounded, $C_G(H)$ is infinite. For example, the quotient centralizer has unbounded order along such a subsequence of alternating quotients of unbounded degree by Hartley’s Theorem B. His theorem supplies a centralizing section in the general classical case, where its additional kernel must also be considered. [Hartley, Theorem B and the deduction of Theorem A](https://doi.org/10.1017/S1446788700032468)

The role of the divisibility hypothesis can be seen in the dihedral group of order eight. Write its elements as $r^is^j$, where $r$ has order four and $srs=r^{-1}$. Take $H=\langle s\rangle$ and quotient by $\langle r^2\rangle$. The image of $r$ commutes with the image of $s$. Its two preimages are $r$ and $r^3$. Multiplying them by $s$ on the left and right gives $r^3s$ and $rs$ in opposite orders, so neither lift commutes with $s$.

Both lifting statements check with Lean 4.35.0, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, trust level zero and warnings treated as errors. From the topic checkout, run `lake env lean --trust=0 -DwarningAsError=true ../../research/coprime-kernel-centralizer/CentralizerLifting.lean` in `lean/environment`.

Kourovka 13.7 remains open. This argument leaves kernels whose order is divisible by $p$ and the passage from general finite subgroups to a uniform representation degree unresolved. Developed in Codex with GPT-6 and shared under CC BY 4.0. [Research discussion](https://github.com/lean4human/L4H-20261217-142419-2F23-FiniteSubgroupCentralizerLinearity/issues/2) · [Frozen target](https://github.com/lean4human/L4H-20261217-142419-2F23-FiniteSubgroupCentralizerLinearity/blob/3d870d56e85fb9d1f01e47e1e6bf02daa913a499/lean/targets/proposition/Target.lean)
