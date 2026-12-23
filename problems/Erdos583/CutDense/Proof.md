# Gallai's path conjecture for large cut-dense graphs

p(G) is the least number of paths that partition E(G). An *odd semi-clique* is K_n, n odd, minus fewer than (n − 1)/2 edges. For q > 0 a graph G is *q-cut-dense* if e(Z, V(G)∖Z) ≥ q|Z||V(G)∖Z| for all Z ⊂ V(G).

**Theorem 1.** For every q > 0 there is n₀ such that the following holds for every q-cut-dense graph G on n ≥ n₀ vertices. We have p(G) ≤ ⌊n/2⌋ if and only if G is not an odd semi-clique. In all cases p(G) ≤ ⌈n/2⌉.

**Theorem 2 (prescribed ends).** For every q > 0 there are ε > 0 and n₀ such that the following holds for every q-cut-dense graph G on n ≥ n₀ vertices. Let P and a_v ∈ {0, 1, 2, 3} (v ∈ V(G)) be integers with a_v ≡ d(v) (mod 2) and d(v) + a_v ≤ 2P for all v, Σ a_v = 2P, and (1/2 − ε)n ≤ P ≤ n. Suppose that at most εn vertices have a_v = 0 and d(v) < 2P. Then G splits into P paths such that every v is an end of exactly a_v of them.

**Corollary 3.** For every q > 0 there are ε > 0 and n₀ such that the following holds for every q-cut-dense graph G on n ≥ n₀ vertices, in which the number o of the vertices of odd degree is at least (1 − ε)n. We have p(G) = o/2 if and only if no degree is larger than o.

**Theorem 4** (a special case, whose proof does not use Theorem KO below; it uses the classical theorems of Section 0 and a consequence of Lovász's theorem that is proved in Section 6). For every q > 0 there is μ > 0 such that for every κ > 0 there is n₀ such that the following holds for every q-cut-dense graph G on n ≥ n₀ vertices. If at most μn vertices have degree more than (1 − κ)n, then p(G) ≤ ⌊n/2⌋.

Label: proved, using the theorems cited in Section 0.

A q-cut-dense graph is connected, and its degrees are at least q(n − 1). Graphs with minimum degree at least (1/2 + ε)n are ε-cut-dense. But a cut-dense graph need not be close to regular or random, and it need not expand. For instance it can be bipartite with parts of any two linear sizes, or such a graph with some vertices added that are adjacent to all others.

"Only if" in Theorem 1 is the edge count: ⌊n/2⌋ paths have at most ⌊n/2⌋(n − 1) edges, and an odd semi-clique has more.

**What was known.** Gallai's conjecture says p(G) ≤ ⌈n/2⌉ for every connected graph G on n vertices. Bonamy and Perrett (arXiv 1609.06257, Question 1.1) ask whether p(G) ≤ ⌊n/2⌋ holds for all connected graphs that are not odd semi-cliques.

* Girão, Granet, Kühn and Osthus (arXiv 1911.05501, Theorem 1.11(i)): for δ > 0 and large n, at most max{o/2, Δ(G)/2} + δn paths. Their condition on the minimum degree and on the cuts is equivalent to q-cut-density, up to the constants. So the approximate form of Theorem 1 is theirs.
* Glock, Kühn and Osthus (arXiv 1503.00494, Theorem 5.1(i)): exactly max{o/2, ⌈(Δ(G) + 1)/2⌉} paths suffice if G is large, lower-(p, ε)-regular and Δ(G) − δ(G) ≤ ηn.
* Peng and Wu (Zenodo 25027084) and J. Williams (Zenodo 25265880): exact results with prescribed ends for large robust expanders of linear minimum degree, for instance for minimum degree at least (1/2 + ε)n.
* Wu and Peng (Zenodo 25040530): exact results for large connected graphs that consist of a bounded number of robust expanders, few exceptional vertices and few edges between the parts (Theorem 1). For a large cut-dense graph with minimum degree at least cn, a packing of at most ⌈max{o, Δ(G)}/2⌉ paths, exactly o/2 if o ≥ Δ(G), that leaves an even graph of maximum degree at most ξn (Theorem 2). At most ⌊n/2⌋ paths for some cut-dense graphs that do not expand: any graph on a vertices joined completely to b > a independent vertices (Theorem 3; b even or b ≥ a + 2), and some bipartite graphs with a large complete part (Theorem 4, Proposition 5). At the end of their Section 5 they write: "A joint choice of packing and absorbable remainder for general cut-dense nonexpanders remains open."
* With no density condition: at most ⌊n/2⌋ paths if the vertices of even degree induce a forest (Pyber 1996), or a graph whose blocks are triangle-free with maximum degree at most 3 (Fan 2005), both as quoted by Bonamy and Perrett. At most ⌈n/2⌉ paths for connected G if at most two vertices have degree above 3 in the graph induced by the vertices of even degree (I. A. Shaik, Zenodo 23134427), and for odd semi-cliques (J. Williams, Zenodo 24687793, from a theorem of Javadi and Miralaei, arXiv 2403.17290).
* Our submissions on #583: ⌊n/2⌋ paths for large graphs, except odd semi-cliques, if few vertices have degree below (1/2 + ε)n (vdteta), if C(n log n)^{2/3} vertices are adjacent to all others (burwwm), or if every vertex is adjacent to at least (1/2 + δ)|A| vertices of a set A with |A| ≥ C(n log n)^{5/6} (3vcp7q). No bipartite graph is in these classes. The others are on complete multipartite graphs and on graphs with one vertex adjacent to all others.

Theorems 1 and 2 split every large cut-dense graph completely, and Theorem 1 gives the bound ⌊n/2⌋ with no error term. For cut-dense graphs that do not expand, the earlier bounds with no error term that we know are for special families: Theorems 3 and 4 and Proposition 5 of Wu and Peng, the results of Pyber, Fan and Shaik, and our submissions named above.

## 0. Conventions and cited theorems

Graphs are simple. X ⊂ Y allows X = Y. n₀ and "large" depend on all constants that are named before. "Typically" means with probability 1 − o(1). o(·) is for the order m or n tending to infinity, all constants fixed. A *linear forest* is a graph whose components are paths; single vertices count as paths. [A] is 1 if A holds and 0 if not.

**Lovász.** *If at most one vertex of a graph on N vertices has even degree, the graph splits into ⌊N/2⌋ paths, and every vertex of odd degree is an end of exactly one of them.* This is known from Lovász (1968). He proved that every graph on N vertices splits into at most ⌊N/2⌋ paths and cycles, and this gives the statement: the N′ ≥ N − 1 odd vertices are ends of paths, N′ is even, so there are at least N′/2 = ⌊N/2⌋ paths, so there are no cycles and all ends are used. A direct proof is in Section 6, so we do not need the general theorem.

**KO** (Kühn and Osthus, Adv. Math. 237 (2013), arXiv 1202.6219, Theorem 1.1). *For every ε > 0 there is n₀ such that every r-regular oriented graph on n ≥ n₀ vertices with r ≥ 3n/8 + εn has a Hamilton decomposition.* An oriented graph is a digraph without loops and cycles of length 2. It is r-regular if all in- and outdegrees are r. A Hamilton decomposition is a partition of the arcs into Hamilton cycles.

**OC.** *Let n be odd and let G have at least as many vertices of degree n − 1 as vertices of degree at most n − 3. If G is not an odd semi-clique, then p(G) ≤ (n − 1)/2.* This is Theorem 1 of our earlier submission vdteta to #583. The full proof is copied in Section 5. It uses a theorem of Bahmanian and Rodger, which is stated there. The method goes back to Hilton (1984), as they write. If exactly (n − 1)/2 edges are missing, the bound is due to Javadi and Miralaei (arXiv 2403.17290).

**KW** (Kőnig, de Werra). *A bipartite multigraph with e edges and all degrees ≤ k splits into k matchings with at least ⌊e/k⌋ edges each.*

**Ghouila-Houri.** *A digraph on h ≥ 2 vertices with all in- and outdegrees ≥ h/2 has a Hamilton cycle.* We read it in the survey of Kühn and Osthus (arXiv 1006.0590, Theorem 1). As there, two vertices may be joined by one arc in each direction. Our digraphs have no loops.

Also Hall's theorem, the integrality of flows and of transportation polytopes, Azuma's inequality, and

**(B)** *Let X be a sum of independent variables with values in [0, χ], or hypergeometric (then χ = 1), and E X ≤ λ. Then |X − E X| ≤ 6√(χλL) + 12χL with probability at least 1 − 2m^{−8}, L = log m.*

**What is taken from others.** Section 5 is Theorem 1 of an earlier submission of ours, and Section 6 is a known result. Both are here with their proofs. Section 3 extends the method of our earlier submission 3vcp7q to #583, and is complete here. To split the vertex set at random into levels and to join matchings between neighbouring levels to paths is an old method for linear arboricity (Alon, Teague and Wormald, web.math.princeton.edu/~nalon/PDFS/arb3.pdf, Lemma 2). Random groups of edges are in Peng and Wu (Section 5). To cover first all edges that are not inside a small set is a usual step of iterative absorption. To give two ends to some of the even vertices, and to get paths from cycles through an added vertex, is in Glock, Kühn and Osthus (proof of Theorem 5.1) and in Peng and Wu. Lemma 1.3 for robust expanders is Lemma 3 of Williams (Zenodo 25265880). Wu and Peng (Theorem 3, Proposition 5) also use Lovász's theorem for the edges that a first family of paths leaves; there cycles remain and are opened. We believe that the following is new. All counts at the vertices outside a small set T are exact, with only n/2 paths and with a prescribed number of ends at every vertex. What is left inside T has only odd degrees (or one even degree), so that Lovász's theorem splits it into exactly the paths that are still missing. So no Hamilton cycle and no balance between two sides is needed where the graph does not expand.

**What we did not open.** Lovász's paper of 1968, the papers of Pyber, Fan and Hilton, and the original papers of Kőnig, de Werra and Ghouila-Houri. We did not check the proof of Theorem KO.

## 1. Linked graphs

Let H be a graph, B ⊂ V(H) and z ≥ |B|. H is *(η, ℓ; z)-linked through B* if for any two vertices u ≠ v of H there is j ∈ {1, …, ℓ} such that there are at least ηz^j sequences (x_1, …, x_j) of different vertices in B∖{u, v} for which u x_1 … x_j v is a path in H. Then every u has at least ηz neighbours in B, since x_1 is one of them and at most z^{j−1} sequences have the same x_1. Always 0 < η ≤ 1.

**Lemma 1.1.** *Let H be (η, ℓ; z)-linked through B, Φ a set of at most ηz/(4ℓ) vertices, F a set of edges with at most ηz/(8ℓ) at each vertex. Then H − F is (η/2, ℓ; z)-linked through B∖Φ. In particular any two vertices u ≠ v are joined by a path (a "link") of length ≤ ℓ + 1 with all inner vertices in B∖Φ, at least one inner vertex and no edge in F.*

Proof. Of ηz^j sequences at most j|Φ|z^{j−1} ≤ ηz^j/4 meet Φ, and at most (j + 1)(ηz/(8ℓ))z^{j−1} ≤ ηz^j/4 use an edge of F. ∎

**Lemma 1.2.** *Let H be (η, ℓ; m)-linked through B, |V(H)| ≤ 2m, m large in terms of η, ℓ, ζ.*
*(a) Let E ⊂ B and let E′ be a uniform random subset of E of a given size ≥ |E|/4 − m^{1/2}. Then typically H is (4^{−ℓ−1}η, ℓ; m)-linked through (B∖E) ∪ E′.*
*(b) Let ζ > 0 and let Z be a uniform random subset of B of a given size z ≥ ζm. Then typically H is (η/2, ℓ; z)-linked through Z.*

Proof. Fix u, v and their j. If |E| ≤ m^{3/4}, at most jm^{j−1/4} sequences meet E, and (a) is clear. Else a given sequence stays with probability at least (1 − o(1))4^{−j} in (a) and at least (1 − o(1))(z/m)^j in (b). The number of sequences that stay changes by at most O(m^{j−1}) if one element of the random set is exchanged. So by Azuma's inequality it differs from its mean by at most m^{j−1/4} with probability at least 1 − exp(−m^{1/3}). There are at most 4m² pairs. ∎

**Lemma 1.3.** *For q ∈ (0, 1] there are η and ℓ such that every graph H on m vertices, m large, with e(Z, V(H)∖Z) ≥ q|Z||V(H)∖Z| for all Z ("q-cut-dense") is (η, ℓ; m)-linked through V(H).*

Proof. All degrees are at least q(m − 1) ≥ qm/2. Let λ = q³/20 and fix u. Let A_0 = N(u), and let A_{i+1} be A_i with all vertices that have at least λm neighbours in A_i. If |V∖A_i| ≥ qm/4, then e(A_i, V∖A_i) ≥ q³m²/8, and if |A_{i+1}∖A_i| < λm, then e(A_i, V∖A_i) < 2λm², a contradiction. So |V∖A_i| < qm/4 for some i ≤ 1/λ. Fix this i. Then each v has at least qm/2 − qm/4 ≥ λm neighbours in A_i. By induction there is λ_h > 0 for every h ≤ 1/λ such that every v ∈ A_h has at least λ_h m^j walks u x_1 … x_j v for some j ≤ h (a walk with j = 0 is the edge uv): of λm neighbours in A_{h−1}, at least λm/h have the same j. So every v has at least λ′m^j walks u x_1 … x_j v for some j with 1 ≤ j ≤ i + 1. At most O(m^{j−1}) of them repeat a vertex. ∎

**Lemma 1.4 (adding vertices).** *Let H be a graph on V(H) = C ∪ X, |C| = m, let H[C] be (η, ℓ; m)-linked through B ⊂ C, and let each x ∈ X have at least λm neighbours in B, where λ ≤ η. Then H is (η′, ℓ + 2; m)-linked through B for some η′ = η′(η, ℓ, λ) > 0, if m is large.*

Proof. Each vertex has at least λm neighbours in B. Let u ≠ v be vertices of H. For at least λ²m²/2 pairs (y, z) of different vertices of B∖{u, v} we have y ∈ N(u), z ∈ N(v). For each pair there are at least ηm^j sequences for y, z in H[C], for some j ≤ ℓ. Take the most frequent j. This gives at least (λ²/(2ℓ))m²·ηm^j walks from u to v with j + 2 inner vertices, all in B, and O(m^{j+1}) of them repeat a vertex or meet {u, v}. ∎

**Lemma 1.5 (a path through all nearly full vertices).** *Let H be (η, ℓ; z)-linked through B, z large, and 0 < ζ ≤ η/(32ℓ²). Let D be a set of vertices, each of them nonadjacent to at most ζ²z vertices of H. Let Φ be a set of at most ζ²z vertices and F a set of edges with at most ζ²z at each vertex. Then for all a ≠ b not in Φ there is a path from a to b in H − F that avoids Φ, contains D∖Φ, and has all its inner vertices in B ∪ D.*

Proof. A vertex d ∈ D∖Φ is nonadjacent in H − F to at most 2ζ²z other vertices. Let Π be a path from a to b in H − F that avoids Φ and has at least 4ζ²z + 2 vertices, and let d ∈ D∖Φ be not on Π. Then Π has two consecutive vertices that are both adjacent to d in H − F. For otherwise at least (|V(Π)| − 1)/2 > 2ζ²z of its vertices are nonadjacent to d. Put d between these two vertices. We repeat this until all of D∖Φ is on the path.

So it is enough to find such a path Π with all inner vertices in B. Let t = ⌈2ζ²z⌉ + 1. We have |B| ≥ ηz, since for some j there are at least ηz^j sequences of j vertices of B, and |B| ≤ z. Take a link from a to a vertex x_1 ∈ B, from x_1 to a vertex x_2 ∈ B, and so on, and the t-th link from x_{t−1} to b. Choose each x_i, and all inner vertices of each link, outside Φ ∪ {a, b} and different from all vertices that are already on the path. At any time at most ζ²z + t(ℓ + 1) + 2 ≤ (2ℓ + 3)ζ²z + 2ℓ + 4 ≤ ηz/(4ℓ) vertices are to be avoided, and at most ζ²z ≤ ηz/(8ℓ) edges at each vertex. So Lemma 1.1 gives the links. Each link has an inner vertex, so the path has at least 2t + 1 ≥ 4ζ²z + 3 vertices. ∎

## 2. The local theorem

**Theorem 2.1.** *For all η ∈ (0, 1] and ℓ ≥ 1 there is ε > 0 such that for every ω ∈ (0, 1] there are ϑ > 0 and m₀ such that the following holds. Let J be a graph on V = C ∪ W, |C| = m ≥ m₀, |W| ≤ ϑm. Let P and a_v ∈ {0, 1, 2, 3} (v ∈ V) be integers with*

(2.1) a_v ≡ d(v) (mod 2) and d(v) + a_v ≤ 2P for all v, Σ a_v = 2P, (1/2 − ε)m ≤ P ≤ m.

*Let k_v = (2P − d(v) − a_v)/2 and B = {v ∈ C : a_v ≥ 1 or k_v = 0}. Suppose that J[C] is (η, ℓ; m)-linked through B and that every w ∈ W has at least ωm neighbours in C. Then J splits into P paths such that every v is an end of exactly a_v of them.*

The set W is empty in all proofs of Section 4. We allow it because it changes little, and because it is what one needs to treat several cut-dense parts at once.

All k_v are integers ≥ 0, and

(2.2) d(v) + a_v + 2k_v = 2P for all v.

If v is an end of a_v of the P paths and all edges are used, then v is on all but k_v of them. By (2.2) and |V| ≤ (1 + ϑ)m,

(2.3) v is nonadjacent to at most 2k_v + (ϑ + 2ε)m + 2 other vertices.

### 2.1. The main lemma

The setting is this. H is a graph on S ∪ T, S ∩ T = ∅, with no edge inside T. S is the disjoint union of S_1, S_2, S_3 (S_1, S_2 may be empty). P′ > 0, a_v ∈ {0, 1, 2, 3} and k_v ≥ 0 (v ∈ S ∪ T) are integers, m is a large integer, and Z_1, …, Z_Q are subsets of T. The hypotheses are

* (H1) |S ∪ T| ≤ 2m, N := |T| ≤ m/100, m/8 ≤ P′ ≤ m, every t ∈ T is in exactly r of the sets Z_q, and 1 ≤ r ≤ Q/4;
* (H2) d_H(s) + a_s + 2k_s = 2P′ for all s ∈ S, and Σ_{S ∪ T} a_v = 2P′;
* (H3) 2θm ≤ 2P′(1 − r/Q) − d_H(t) − 2k_t ≤ 8θm for all t ∈ T;
* (H4) | |N_H(s) ∩ Z_q| − (r/Q)|N_H(s) ∩ T| | ≤ m^{0.9} for all s ∈ S and all q;
* (H5) every s ∈ S_1 has at least β_1m neighbours in S_2 ∪ S_3, every s ∈ S_2 at least β_2m in S_3, every s ∈ S_3 at least β_3m in T, and |S_1| ≤ ϱβ_1m, |S_2| ≤ ϱβ_2m.

**Lemma 2.2.** *Let β_2, β_3, θ ∈ (0, 1], Q ∈ ℕ and ϱ = θβ_2β_3/10⁴. For every β_1 ∈ (0, 1] there is m₀ such that (H1) to (H5) and m ≥ m₀ imply the following. The set {1, …, P′} splits into I_1, …, I_Q with |I_q| ≤ P′/Q + m^{0.1}. For every q and i ∈ I_q there are a set K_i ⊂ (S ∪ T)∖Z_q, two different vertices v_i^+, v_i^− ∉ Z_q ∪ K_i, and a subgraph F_i of H with V(F_i) = (S ∪ T)∖(Z_q ∪ K_i), with an orientation, such that F_i with the additional arc v_i^+ → v_i^− is a union F_i′ of disjoint directed paths (single vertices count as paths), and*
*(a) every edge of H is in exactly one F_i;*
*(b) every v ∈ S ∪ T is in exactly k_v of the sets K_i, and is a_v times one of the vertices v_i^+, v_i^−;*
*(c) every s ∈ S∖K_i has an arc in and an arc out in F_i′;*
*(d) F_i′ has at most 50θN components;*
*(e) for every t ∈ T, the number of the i such that t ∈ V(F_i) has no arc in in F_i′, plus the same number for arcs out, is at most 13θm.*

The proof is in Section 3. By (c) every component of F_i′ begins and ends in T.

### 2.2. Constants and special paths

Let η, ℓ be given. Let η_1 = min(η, η′(η, ℓ, min(η, 1/2))) with the function of Lemma 1.4, ℓ_1 = ℓ + 2, ζ = η_1/(32ℓ_1²), μ = η/(16ℓ). Choose in this order

* γ = min(ζ²/8, μ/20, 1/200), r = ⌈60/γ⌉, Q_II = 50r², δ = 10^{−9}γ², θ_II = δγ/3;
* ϱ_II = ϱ for β_2 = η/2, β_3 = γ/4, θ = θ_II, and κ = min(δγ/8, ϱ_II·η/20) (in Case I κ ∈ (0, 1] can be any number);
* γ_I = min(κ/16, μ/6, ζ²/8), Q_I = ⌈8/κ⌉, θ_I = (ηγ_I/(10⁴ℓ²Q_I))², ϱ_I = ϱ for β_2 = 1, β_3 = ηγ_I/5, θ = θ_I;
* ε = γ_I/20. For given ω let ϑ = min(ε, ϱ_Iω/4, ϱ_IIω/4). m is large in terms of all these.

We prove a little more in Case I:

**Proposition 2.3.** *Let κ ∈ (0, 1] be any number, and let γ_I, Q_I, θ_I, ϱ_I, ε, ϑ be defined from η, ℓ, κ, ω as above. Then there is m₀ such that the conclusion of Theorem 2.1 holds for m ≥ m₀ if at most μm vertices v ∈ C have k_v < κm, μ = η/(16ℓ).*

Let D = {v ∈ C : k_v < κm}. By (2.3)

(2.4) every v ∈ D is nonadjacent to at most 3κm other vertices.

Case I is |D| ≤ μm (Proposition 2.3), and Case II is |D| > μm.

**Special paths.** Let T ⊂ C, |T| ≤ ζ²m/4, let 0.4γ_Im ≤ N_1 ≤ ζ²m/8 and D′ = {v ∈ V∖T : k_v < N_1}. By (2.3) every v ∈ D′ is nonadjacent to at most 2N_1 + 3εm + 2 ≤ 3N_1 ≤ ζ²m other vertices. So it has at least m/2 neighbours in C, and by Lemma 1.4 J[C ∪ D′] is (η_1, ℓ_1; m)-linked through C. Suppose that a set of edges is already used, at most ζ²m at each vertex, and that Φ ⊃ T is a set of at most ζ²m vertices. Then by Lemmas 1.1 and 1.5, for all a ≠ b in (C ∪ D′)∖Φ,

(2.5) there are a path from a to b of length at most ℓ_1 + 1 with all inner vertices in C, and a path from a to b in J[C ∪ D′] that contains D′∖Φ, both without used edges and without vertices of Φ.

### 2.3. Case I: |D| ≤ μm, proof of Proposition 2.3

Let Q = Q_I, θ = θ_I. Let N be the largest multiple of 2Q with N ≤ γ_Im, z = N/Q, and D′ = {v ∈ V : k_v < N}. By (2.3) every v ∈ D′ is nonadjacent to at most 3N other vertices. If |D′| = 1 let w be its element, and if |D′| ≥ 2 let w_1, w_2 be two elements of it. Call these one or two vertices *hubs*. Let T_0 be the set of the vertices of B∖D that are adjacent to all hubs. At most μm + 6N ≤ 2μm = ηm/(8ℓ) vertices of B are not in T_0. So by Lemma 1.1 J[C] is (η/2, ℓ; m)-linked through T_0, and |T_0| ≥ ηm/2.

Choose disjoint sets Z_1, …, Z_Q ⊂ T_0 with z elements each, uniformly at random, and let T = ∪Z_q, S = V∖T. So |T| = N, every t ∈ T is in one Z_q, k_t ≥ κm > N, so a_t ≥ 1 by the definition of B, and D′ ⊂ S. Typically the following hold.

* (I.1) For every q, J[C] is (η/4, ℓ; z)-linked through Z_q (Lemma 1.2(b)). So every v ∈ C has at least (η/4)z neighbours in every Z_q and at least (η/4)N in T.
* (I.2) ||N(v) ∩ Z_q| − |N(v) ∩ T|/Q| ≤ m^{0.9} for all v and q.
* (I.3) Every w′ ∈ W has at least ωm/2 neighbours in C∖T, since |T| ≤ |T_0|/4.

Fix such sets.

**Case I.1: |D′| ≤ 1.** Let P′ = P − N/2. Let H be J without the edges inside T and, if the hub w exists, without the N edges from w to T. Let a′_s = a_s for s ∈ S and a′_t = a_t − 1 for t ∈ T. So Σ a′_v = 2P′. For s ∈ S let k′_s = k_s − N/2 if s is not the hub, and k′_w = k_w. Then k′_s ≥ 0, and (H2) holds with a′, k′: d_H(w) = d(w) − N.

**Case I.2: |D′| ≥ 2.** Let P′ = P − N. Choose N different vertices e_1, …, e_{N/2}, e′_1, …, e′_{N/2} in T_0∖T. They have a ≥ 1 and are not in D′, as they are in B∖D. By (2.5) with N_1 = N we find one after the other, for j = 1, …, N/2,

* a path R_j from w_2 to e′_j that avoids T ∪ {e_j, w_1} and has at most ℓ_1 + 2 vertices, and a path R′_j from e_j to w_1 that avoids T ∪ V(R_j) and contains D′∖V(R_j). Let A_j = R_j ∪ R′_j;
* a path A′_j from w_1 to w_2 that avoids T and contains D′,

all with vertices in C ∪ D′ and pairwise without common edges. At each step at most 2N ≤ ζ²m edges at a vertex are used. Let H be J without the edges inside T, the edges of all A_j and A′_j, and the 2N edges from w_1, w_2 to T. Let a′_v be a_v, lowered by 1 if v ∈ T or v is one of the e_j, e′_j. So Σ a′_v = 2P − 2N = 2P′. For s ∈ S let c(s) be the number of the graphs A_1, …, A_{N/2}, A′_1, …, A′_{N/2} that contain s, and k′_s = k_s − (N − c(s)). If s ∈ D′, then c(s) = N. If not, then k_s ≥ N. So k′_s ≥ 0. The vertex s loses 2c(s) edges, but 2c(s) − 1 if it is one of the e_j, e′_j (for a hub: N edges in the A_j, A′_j and N edges to T, and c = N). So d_H(s) + a′_s + 2k′_s = 2P − 2N = 2P′, which is (H2).

**The main paths in Case I.** For t ∈ T we have d_H(t) ≤ d(t) ≤ 2P − 2k_t ≤ 2P − 2κm, so 2P′(1 − 1/Q) − d_H(t) ≥ 2κm − 2N − 2m/Q ≥ κm. Let k′_t ≥ 0 be the integer for which 2P′(1 − 1/Q) − d_H(t) − 2k′_t is in [2θm, 2θm + 2). So (H3) holds with r = 1. (H1) is clear, and (H4) follows from (I.2), since a hub has no neighbour in T in H and the other s ∈ S have the same neighbours in T in H and in J. Let S_1 consist of W and the hubs, S_2 = ∅, S_3 = S∖S_1, β_1 = ω/3, β_2 = 1, β_3 = ηγ_I/5. The vertices in W∖D′ are not on the paths A_j, A′_j. The vertices in D′ are nonadjacent in J to at most 3N vertices and lose at most 2N edges to S. So (H5) follows from (I.1), (I.3) and |S_1| ≤ ϑm + 2 ≤ ϱ_Iβ_1m.

Lemma 2.2 gives F_i and F_i′ for i ≤ P′. We treat the colours i one after the other, and turn F_i into a path. Let i ∈ I_q. Let Π be the set of the components of F_i′ that are not single vertices. (Single vertices are in T and are dropped.) |Π| ≤ 50θN, and Π contains the path with the arc v_i^+ → v_i^−. Arrange Π in a cyclic order. Join the last vertex of each path to the first vertex of the next path (of the same path if |Π| = 1) by a link in J[T] with at least one inner vertex, all inner vertices in Z_q, such that the links have no common inner vertices and no edge is used that was used before, in this or an earlier colour. This gives a cycle through v_i^+ → v_i^−, and without this arc a path with the ends v_i^+ and v_i^−, which contains all edges of F_i and all of S∖K_i.

*The links exist.* A vertex t ∈ Z_q is *full* if it has been an inner vertex of links in at least θ^{1/2}m colours. We also avoid full vertices. The number of inner vertices of links, over all colours in I_q, is at most |I_q|·ℓ·50θN ≤ 51ℓθmz. So at most 51ℓθ^{1/2}z vertices of Z_q are full. In colour i at most 50ℓθN = 50ℓθQz vertices are used. The sum is less than ηz/(16ℓ). By (e) at most 13θm + 2θ^{1/2}m + 2 ≤ 3θ^{1/2}m edges of J[T] at a vertex t ∈ T are used at any time, and 3θ^{1/2}m ≤ ηz/(32ℓ). So by (I.1) and Lemma 1.1 (for Z_q, z, η/4) the links exist.

So we have P′ paths. They use every edge of H exactly once, some edges inside T at most once, and no other edges. Each v is an end of a′_v of them.

**The end of Case I.** Let R be the graph of the edges of J inside T that are not used, in Case I.1 together with the edges from w to T if the hub exists. Let t ∈ T. The main paths use at t a number of edges that is ≡ a′_t = a_t − 1 ≡ d(t) − 1 (mod 2). In Case I.2 there are two more edges, w_1t and w_2t, which are not in R. So the degree of t in R is odd in all cases.

*Case I.1.* R has the N vertices of T, which have odd degree, and perhaps w, which has the even degree N. By Lovász's theorem R splits into N/2 paths such that each t ∈ T is an end of exactly one of them. With the main paths these are P′ + N/2 = P paths, and each v is an end of a_v of them.

*Case I.2.* R has N vertices, all of odd degree. So it splits into paths L_1, …, L_{N/2} such that each t ∈ T is an end of exactly one of them. Let x_j, y_j be the ends of L_j. The graphs

e_j R′_j w_1 y_j L_j x_j w_2 R_j e′_j and x_j w_1 A′_j w_2 y_j

are paths. For all j together they use every edge of R, of the A_j and A′_j, and every edge from w_1, w_2 to T once. Their ends are the e_j, e′_j and each t ∈ T once. With the main paths these are P′ + N = P paths, and each v is an end of a_v of them. ∎ (Case I)

### 2.4. Case II: |D| > μm

Let r be as in 2.2, Q = Q_II, θ = θ_II, N = ⌈γm⌉. Let T be a uniform random subset of D with N elements, S = V∖T. We have N ≤ |D|/10, and by (2.4) and 3κm ≤ δN/2 every t ∈ T has

(2.6) d_T(t) ≥ N − 1 − δN/2,

where d_T(t) is its degree in J[T]. Let E_0 be the set of the v ∈ C with fewer than |D|/2 neighbours in D. By (2.4) there are at most 3κm|D| pairs (d, v) ∈ D × C of nonadjacent vertices d ≠ v, so |E_0| ≤ 7κm, and D ∩ E_0 = ∅. Typically every v ∈ C∖E_0 has at least 0.49N neighbours in T, and every w ∈ W has at least 0.8ωm neighbours in C∖T. Fix such a T.

**Number of the special paths.** 2x + 2(P − x)r/Q grows by at most 2 if the integer x grows by 1. So there is an integer P″ with

(2.7) |2P″ + 2P′r/Q − (1 − 2δ)N| ≤ 2, P′ = P − P″.

As r/Q = 1/(50r) ≤ γ/3000, we have 2 ≤ 2P′r/Q ≤ N/1500, so 0.999N ≤ 2P″ ≤ (1 − 2δ)N.

**The special paths outside T.** Choose y ≠ y′ in D∖T. As Σ a_v ≥ (1 − 2ε)m and a_v ≤ 3, there are 2P″ different vertices e_1, …, e_{P″}, e′_1, …, e′_{P″} in C∖(T ∪ {y, y′}) with a ≥ 1. Let N_1 = P″ in 2.2, so D′ = {s ∈ S : k_s < P″}. By (2.5) we find one after the other, for i ≤ P″, a path R_i from e′_i to y′ that avoids T ∪ {e_i, y} and has at most ℓ_1 + 2 vertices, and a path R′_i from e_i to y that avoids T ∪ V(R_i) and contains D′∖V(R_i), all with vertices in C ∪ D′ and pairwise without common edges. Let A_i = R_i ∪ R′_i. At most 2P″ ≤ N edges at a vertex are used.

By (2.4) y and y′ are both adjacent to all but δN vertices of T. So we can choose disjoint sets U ⊂ N(y) ∩ T, U′ ⊂ N(y′) ∩ T with P″ elements each. Let H be J without the edges inside T, the edges of all A_i, the edges from y to U and the edges from y′ to U′. For s ∈ S let c(s) be the number of the A_i that contain s, k′_s = k_s − (P″ − c(s)), and a′_s = a_s − 1 if s is one of the e_i, e′_i and a′_s = a_s if not. For t ∈ T let k′_t = k_t, a′_t = a_t. As in Case I.2, k′_s ≥ 0, Σ a′_v = 2P′ and (H2) holds. (y has one edge in each A_i and P″ edges to U, and c(y) = P″. The same holds for y′.)

**The sets Z_q.** Each t ∈ T chooses, independently and uniformly at random, a set of r elements of {1, …, Q}, and is in Z_q for the elements q of this set. Two vertices t ≠ t′ in T are *together in q* if both are in Z_q. An edge tt′ of J[T] is *reserved* for the least q in which t and t′ are together, and it is *free* if there is no such q. Typically for all q

* (II.1) |Z_q| = (1 + o(1))rN/Q; so |Z_q| ≥ 59m/Q and |Z_q| ≥ γN/3100;
* (II.2) for every t ∈ T there are at most |Z_q|/45 vertices in Z_q∖{t} that are together with t in some q′ ≠ q (for t′ ∈ Z_q the probability is at most r(r − 1)/(Q − 1) ≤ 1/50), and at most |Z_q|/100 vertices of Z_q∖{t} are not adjacent to t (by (2.4));
* (II.3) ||N_H(s) ∩ Z_q| − (r/Q)|N_H(s) ∩ T|| ≤ m^{0.9} for all s ∈ S.

So if t ∈ Z_q, then for all but |Z_q|/30 of the z ∈ Z_q∖{t} there is an edge tz that is reserved for q. If t ∈ T∖Z_q, then for all but |Z_q|/30 of the z ∈ Z_q there is a free edge tz.

**The hypotheses of Lemma 2.2.** For t ∈ T we have d_H(t) = d(t) − d_T(t) − [t ∈ U ∪ U′] and d(t) = 2P − a_t − 2k_t. So

2P′(1 − r/Q) − d_H(t) − 2k_t = d_T(t) + a_t + [t ∈ U ∪ U′] − 2P″ − 2P′r/Q,

and by (2.6) and (2.7) this is between δN and 2.5δN. This gives (H3) for θ = δγ/3. (H1) is clear, and (H4) is (II.3). Let S_1 = W, S_2 = E_0, S_3 = C∖(T ∪ E_0), β_1 = ω/2, β_2 = η/2, β_3 = γ/4. In H the s ∈ S_3∖{y, y′} have at least 0.49N neighbours in T, and y, y′ at least N − δN − P″. A vertex of E_0 has at least ηm neighbours in C, so in H at least ηm − N − 7κm − N ≥ ηm/2 in S_3. A vertex of W∖D′ is on no A_i and has at least 0.8ωm neighbours in S_2 ∪ S_3. A vertex of W ∩ D′ is nonadjacent to at most 3P″ vertices, so in H it has at least m/2 neighbours in S_2 ∪ S_3. Finally |S_1| ≤ ϑm ≤ ϱ_IIβ_1m and |S_2| ≤ 7κm ≤ ϱ_IIβ_2m. So (H5) holds, and Lemma 2.2 gives F_i and F_i′ for i ≤ P′.

**Closing a main colour.** We treat the colours one after the other. Let i ∈ I_q, and let Π be the set of all components of F_i′, also the single vertices. Then |Π| ≤ 50θN ≤ 17δγN ≤ |Z_q|/1000.

*Step 1.* Let π ∈ Π have the first vertex t and the last vertex t′ (t = t′ is possible). Both are in T∖Z_q. We choose vertices z_π, z′_π in Z_q, all different for all π ∈ Π, and free edges z_πt and t′z′_π that have not been used. We call these edges *attachments*, received by z_π and z′_π. We choose only z ∈ Z_q that are not *full*, which means that z has received fewer than 10δN attachments in the colours of I_q.

These choices are possible. In the colours of I_q there are at most |I_q|·100θN ≤ 34δN²/Q attachments. So at most 3.4N/Q ≤ |Z_q|/15 vertices of Z_q are full. At a vertex t ∈ T at most 13θm ≤ 5δN edges were used for attachments of t, by (e), and at most r(10δN + 1) for attachments that t received, in the colours of the r sets I_{q′} with t ∈ Z_{q′}. The sum is at most 700δN/γ ≤ |Z_q|/400. At most |Z_q|/500 vertices of Z_q were chosen in this colour. As 1/30 + 1/15 + 1/400 + 1/500 < 1, there is always a possible z.

*Step 2.* Now we have the |Π| directed paths z_π π z′_π and the other vertices of Z_q as single vertices. These are h = |Z_q| − |Π| disjoint directed paths. They cover (S ∪ T)∖K_i, and all begin and end in Z_q. Let 𝒟 be the digraph with these paths as vertices and an arc from π to π′ ≠ π if the last vertex of π is joined to the first vertex of π′ by an edge that is reserved for q and was not used in an earlier colour. Edges reserved for q are used only in this step for the colours of I_q, at most 2 at each vertex for each colour, and 2|I_q| ≤ 2m/Q + 2m^{0.1} ≤ |Z_q|/29. The first vertices of our paths are all but |Π| vertices of Z_q. So the outdegrees in 𝒟 are at least |Z_q|(1 − 1/30 − 1/1000 − 1/29) − 2 ≥ h/2, and the same holds for the indegrees. By Ghouila-Houri's theorem 𝒟 has a Hamilton cycle. This gives a cycle with the vertex set (S ∪ T)∖K_i through the arc v_i^+ → v_i^−. No edge appears twice in it: the edges of 𝒟 are inside Z_q and the attachments are not, and h ≥ 3. Without the arc we get a path with the vertex set (S ∪ T)∖K_i and the ends v_i^+, v_i^−.

So we have P′ main paths. They use every edge of H once, and some edges inside T, each at most once. Every v ∈ V is on all but k′_v of them, and it is an end of a′_v of them.

**The rest inside T.** Let R be the graph of the unused edges inside T. At t ∈ T the main paths use 2(P′ − k_t) − a_t edges. By (2.2)

(2.8) d_R(t) = 2P − a_t − 2k_t − [t ∈ U ∪ U′] − 2(P′ − k_t) + a_t = 2P″ − [t ∈ U ∪ U′].

*R has an orientation in which every t ∈ T has outdegree o(t) = P″ − [t ∈ U′] and indegree P″ − [t ∈ U].* By Hall's theorem (every edge chooses one of its ends as its tail) it is enough that Σ_T o(t) = e(R), which follows from (2.8), and that Σ_X o(t) ≥ e(R[X]) for all X ⊂ T. We have 2o(t) = d_R(t) + β(t), β(t) = [t ∈ U] − [t ∈ U′]. So 2Σ_X o(t) = 2e(R[X]) + e_R(X, T∖X) + Σ_X β(t), and |Σ_X β(t)| = |Σ_{T∖X} β(t)| ≤ min(|X|, |T∖X|). By (2.8) every t has at least 0.99N neighbours in R, so every vertex of the smaller one of X, T∖X has at least 0.4N neighbours in the other one. So e_R(X, T∖X) ≥ min(|X|, |T∖X|).

Add a new vertex ŷ and the arcs ŷ → u (u ∈ U) and u → ŷ (u ∈ U′). We get a P″-regular oriented graph D⁺ on N′ = N + 1 vertices, and P″ ≥ 0.499N′ > (3/8 + 0.1)N′.

By Theorem KO D⁺ splits into P″ Hamilton cycles. The i-th of them contains one arc ŷ → u_i with u_i ∈ U and one arc u′_i → ŷ with u′_i ∈ U′. Without ŷ it is a path from u_i to u′_i with the vertex set T. Together with the edges yu_i, u′_iy′ and A_i it is a path from e_i through y, u_i, u′_i, y′ to e′_i. These P″ paths use all edges of R, all edges of the A_i, all edges from y to U and from y′ to U′, each once. With the main paths they are P paths, they use every edge of J once, and each v is an end of a_v of them. ∎

## 3. Proof of Lemma 2.2

This is the method of our earlier submission 3vcp7q, here with a linear set T and with three classes of exact vertices. L = log m, and o(1) is for m → ∞ with all β_i, θ, Q fixed. We make several random choices one after the other. Every statement with "typically" in this section is a family of at most m³ events, one for each choice of at most two vertices, two groups, two levels and a class. Each of them fails with probability at most 2m^{−8} by (B), given all earlier choices. So all of them hold together with positive probability. We have Σ_T a_v ≤ 3N < 2P′ by (H1), so S is not empty. By (H5) S_3 is not empty, and so N ≥ β_3m. We write d for d_H, N(v) for N_H(v), and ρ = 1 − r/Q ≥ 3/4.

### 3.1. Groups, tokens, levels

Let K be the least even integer ≥ m^{1/100}, M = Q⌈KL²⌉, υ = K^{−1/2}. There are M groups. Group g has p_g ∈ {p, p + 1} colours, p = ⌊P′/M⌋, Σ p_g = P′. Give M/Q groups to every q, and write q(g) = q for them. I_q is the set of the colours in these groups. So |I_q| ≤ P′/Q + M/Q ≤ P′/Q + m^{0.1}. We have

(3.1) m/M ≤ 8.1p, pM ≤ m, p = o(m/K), and p is larger than a fixed power of m.

A vertex t ∈ T is *active* in g if t ∉ Z_{q(g)}. So t is active in exactly ρM groups. Every s ∈ S is active in all groups.

**Tokens.** *We can deal a_v tokens of every v to the boxes (g, +), (g, −) such that each box gets p_g tokens, v has at most one token in each group, and none in a group in which it is not active.* By the integrality of flows (source → v → (v, g) → (g, ±) → sink, with capacity 1 from v to (v, g)) it is enough to find a fractional solution. Each t ∈ T gives a_t/(ρM) to each group where it is active. A group g gets a number y_g ≤ 3N/(ρM) ≤ 4N/M < 2p_g from T. Each s ∈ S gives a_s(2p_g − y_g)/A to g, where A = Σ_S a_s = Σ_g (2p_g − y_g) ≥ 2P′ − 3N ≥ P′. This is less than 1. Split every amount into halves for (g, +) and (g, −). Fix an integral solution.

**Levels.** Independently for all v and g choose a level φ_g(v):
* v has a token in (g, +): uniform on {4, …, K/2}; a token in (g, −): uniform on {K/2 + 1, …, K − 3};
* v ∈ S_i without token in g: uniform on {5 − i, …, K − 4 + i}, the *levels of S_i*;
* t ∈ T active in g without token in g: 1 with probability υ, K with probability υ, else uniform on {2, …, K − 1};
* t ∈ T not active in g: φ_g(t) = 0.

T is *later* than all S_i, and S_j is later than S_i if j > i. The lowest and the highest level of S_i are its *extreme* levels. The levels next to them outside, 4 − i and K − 3 + i, are not levels of S_i or of an earlier class, but all later classes have them. Each group has at most 2p + 2 = o(m/K) vertices with a token in it. By (B) typically the following hold for all vertices u ≠ v and all groups g ≠ g′.

* (L1) The number of the groups in which |φ_g(u) − φ_g(v)| = 1 and both levels are ≥ 1 is (1 + o(1))2M/K if u, v ∈ S, and (1 + o(1))2ρM/K if exactly one of them is in T. This is still true if we count only groups in which u and v have no extreme level. (Elements of T have no extreme levels.)
* (L2) Let A = N(u) ∩ S_i and x a level of S_i, or A = N(u) ∩ T∖Z_{q(g)} and 2 ≤ x ≤ K − 1. Then |{v ∈ A : φ_g(v) = x}| = |A|/K + o(m/K). If A = N(u) ∩ T∖Z_{q(g)} and x ∈ {1, K}, it is υ|A| + o(υm). At most 3υN vertices t ∈ T have φ_g(t) ∈ {1, 2, K − 1, K}.
* (L3) Let A = N(u) ∩ S_i and let x, x′ be levels of S_i, or A = N(u) ∩ T∖(Z_{q(g)} ∪ Z_{q(g′)}) and 2 ≤ x, x′ ≤ K − 1. Then at least |A|/K² − o(m/K²) vertices v ∈ A have φ_g(v) = x and φ_{g′}(v) = x′.
* (L4) Each s ∈ S has an extreme level in at most 3M/K groups. Each t ∈ T has a level in {1, 2, K − 1, K} in at most 3υM groups.

Proof of (L1) to (L4). All levels are independent. A vertex has tokens in at most 3 groups, and at most 2p + 2 vertices have a token in a given group. A vertex with a token in g has each level with probability at most 3/K there, and only levels from 4 to K − 3. A vertex without a token has each of its levels, apart from 0, 1 and K for t ∈ T, with probability (1 + O(υ + 1/K))/K. Note that K ≤ 2m^{1/100}, QL² ≤ M/K ≤ 2QL².

(L1) Leave out the at most 6 groups in which u or v has a token; 6 = o(M/K). In every other group in which both are active the event has probability Σ_x P(φ_g(u) = x)P(|φ_g(v) − x| = 1) = (2 + O(υ + 1/K))/K, since the two distributions are uniform up to a part of weight O(υ + 1/K). To exclude the extreme levels changes this by O(υ/K). There are M or ρM such groups up to 6. So the mean is as stated, and the error in (B) with χ = 1 and λ = 3M/K is O((LM/K)^{1/2} + L) = O(L^{3/2}) = o(M/K).

(L2) The events φ_g(v) = x, v ∈ A, are independent. The vertices with a token in g change the mean by O(p/K) or O(υp). So the mean is |A|/K + o(m/K), or υ|A| + o(υm) for x ∈ {1, K}. The error in (B) is O((mL)^{1/2}) = o(m/K). For the last statement the mean is at most N(2υ + 2/(K − 2)) = (2 + o(1))υN, and the error is O((NL)^{1/2}) = o(υN), as N ≥ β_3m.

(L3) Leave out the at most 4p + 4 = o(m) vertices with a token in g or g′. For every other v ∈ A the levels in g and g′ are independent, and the probability is (1 − o(1))/K². So the mean is at least |A|/K² − o(m/K²), and the error in (B) is O((mL)^{1/2}) = o(m/K²).

(L4) The means are at most 2M/(K − 6) + 3 and 2υM + 2M/(K − 2). The errors are O((LM/K)^{1/2} + L) = o(M/K) and O((LυM)^{1/2} + L) = o(υM). ∎

**Which vertex decides.** An edge inside a class S_i is *free*. An edge sv with s ∈ S_i and v in a later class *belongs to* s. Let Fl(s) be the set of the v for which sv belongs to s. So every edge of H is free or belongs to one vertex. We put each edge uv into one group g such that |φ_g(u) − φ_g(v)| = 1 and both levels are ≥ 1. The *slots* of v are (g, +), (g, −) for the groups g where v is active. The edge uv is in the slot (g, +) of v if φ_g(u) = φ_g(v) + 1, and in (g, −) if φ_g(u) = φ_g(v) − 1.

### 3.2. Exact slots at S

For s ∈ S choose integers k_{s,g} ∈ {⌊k_sp_g/P′⌋, ⌈k_sp_g/P′⌉} with Σ_g k_{s,g} = k_s, and let b_g(s) = p_g − k_{s,g}. As k_s ≤ P′ by (H2), b_g(s) ≥ 0. For a slot σ = (g, ±) of s let τ_σ be 1 if s has a token in the box (g, ±), else 0. We want exactly b_g(s) − τ_σ edges in the slot σ of s. By (H2) the sum of these numbers over all slots is 2(P′ − k_s) − a_s = d(s), and

(3.2) b_g(s) = (P′ − k_s)/M + O(1) = d(s)/(2M) + O(1).

First put every free edge ss′ into a random group with |φ_g(s) − φ_g(s′)| = 1. Then treat all s ∈ S_1, then all s ∈ S_2, then all s ∈ S_3. When s is treated, let L_σ(s) be the number of the edges that are already in the slot σ of s. These are free edges and edges to earlier classes. We put the edges that belong to s into groups such that the slot σ gets exactly

x_σ = b_g(s) − τ_σ − L_σ(s)

of them. By the above Σ_σ x_σ = |Fl(s)|.

**Outer slots.** Let s ∈ S_i. The slot (g, −) if φ_g(s) = 5 − i, and the slot (g, +) if φ_g(s) = K − 4 + i, are *outer*, with the *partner level* 4 − i or K − 3 + i. S_i and the earlier classes do not have this level. If s has a token in g and an extreme level there, then i = 1 and the token is in the other box of g. So x_σ = b_g(s) ≤ p + 1. Let Cand_σ(s) be the set of the v ∈ Fl(s) that have the partner level of σ in g, and do not have the partner level of any other outer slot σ′ of s in the group of σ′. Typically

(3.3) |Cand_σ(s)| ≥ β_im/(2K) if i ≤ 2, |Cand_σ(s)| ≥ β_3υm/2 if i = 3.

Indeed by (H5), (H4) and (L2) at least 0.9β_im/K or 0.7β_3υm elements of Fl(s) have the partner level in g. Given the levels of s, each of them violates the last condition with probability at most (3M/K)·2υ = O(L²K^{−1/2}) = o(1), independently. Let s send x_σ edges to a uniform random subset of x_σ elements of Cand_σ(s), independently for all outer slots and all s. Let Sel(s) be the set of all chosen v. So |Sel(s)| ≤ (3M/K)(p + 1) = o(m).

**Inner slots.** The other slots of s are *inner*. Let N″(s) = Fl(s)∖Sel(s). For v ∈ N″(s) let A_s(v) be the set of the inner slots (g, ±) of s with φ_g(v) = φ_g(s) ± 1 and φ_g(v) ≥ 1. By (L1), |A_s(v)| = (1 + o(1))2M/K if v ∈ S and (1 + o(1))2ρM/K if v ∈ T. Let X_σ be the sum of 1/|A_s(v)| over the v ∈ N″(s) with σ ∈ A_s(v), and ξ_σ = x_σ − X_σ. So Σ ξ_σ = 0. We use

**Lemma 3.1** (3vcp7q, Lemma 4). *Let n′ ≥ 3 slots be given. Some of them are paired; σ̄ is the partner of σ. For each v in a finite set N″ let A(v) be a nonempty set of slots without a pair σ, σ̄. Suppose that T_{σσ′} = {v : σ, σ′ ∈ A(v)} is not empty for any two different slots that are not paired with each other. Let x_σ be integers with Σ x_σ = |N″|, X_σ = Σ_{v : σ ∈ A(v)} 1/|A(v)|, ξ_σ = x_σ − X_σ. Put f(σ) = ((n′ − 1)ξ_σ − ξ_σ̄)/(n′(n′ − 2)) if σ has a partner, f(σ) = ξ_σ/n′ if not, and*

w(v, σ) = 1/|A(v)| + Σ_{σ′ ∈ A(v), σ′ ≠ σ} (f(σ) − f(σ′))/|T_{σσ′}| for σ ∈ A(v).

*Then Σ_σ w(v, σ) = 1 for all v and Σ_v w(v, σ) = x_σ for all σ. If w ≥ 0, there is a random map v ↦ σ(v) ∈ A(v) that always takes each value σ exactly x_σ times, with P(σ(v) = σ) = w(v, σ).*

Proof. The differences cancel in Σ_σ w(v, σ). For a pair, f(σ) + f(σ̄) = (ξ_σ + ξ_σ̄)/n′. So Σ f = Σ ξ/n′ = 0. Moreover Σ_v w(v, σ) − X_σ is the sum of f(σ) − f(σ′) over all σ′ ∉ {σ, σ̄}. If σ has a partner, this is (n′ − 2)f(σ) + f(σ) + f(σ̄) = (n′ − 1)f(σ) + f(σ̄) = ξ_σ. If not, it is (n′ − 1)f(σ) + f(σ) = ξ_σ. The matrices w ≥ 0 with these row and column sums that vanish outside the sets A(v) form a transportation polytope with integral margins. Its vertices are 0-1 matrices, and w is a convex combination of them. Choose a vertex with its weight. ∎

The slots (g, +), (g, −) are paired if both are inner. For inner slots σ, σ′ of different groups g, g′ typically

(3.4) |T_{σσ′}| ≥ β_im/(3K²).

Indeed for i = 1 at least β_1m/2 elements of Fl(s) are in S_2 or at least β_1m/2 are in S_3, for i = 2 at least β_2m are in S_3, and for i = 3 at least (1 − 2r/Q)β_3m − o(m) ≥ β_3m/2 − o(m) are in T∖(Z_{q(g)} ∪ Z_{q(g′)}). Use (L3). Of the v ∈ Sel(s) only o(m/K²) have the levels that fit σ and σ′: if v was chosen for an outer slot of a group g″ ∉ {g, g′}, then given this its levels in g and g′ are independent, and each value that fits σ or σ′ has probability at most 3/K (such a value is between 2 and K − 1), so there are O(|Sel(s)|/K² + L) such v. If g″ = g, then v has the partner level of the outer slot in g and does not fit σ.

**Lemma 3.2.** *Typically the following hold for i = 1, 2, 3 and all s ∈ S_i.*
*(a) |ξ_σ| = o(p) for all inner slots σ of s if i = 1, and |ξ_σ| ≤ 100ϱp if i ≥ 2.*
*(b) The weights of Lemma 3.1 for N″(s), A_s(v), x_σ are w(v, σ) = (1 + e)/|A_s(v)| with |e| = o(1) if i = 1 and |e| ≤ θ/5 if i ≥ 2. So w ≥ 0, and we choose the random maps of Lemma 3.1, independently for all s ∈ S_i given everything before.*
*(c) If i ≤ 2, then in every slot of every v in a later class than S_i there are at most 30ϱp edges that belong to vertices of S_i.*

Proof. By induction on i. 

(a) Let σ = (g, +) be inner and x = φ_g(s). The slots (g, −) are the same. Then x + 1 is a level of S_i, and of all later classes, and 2 ≤ x + 1 ≤ K − 1. By (L2) s has |N(s) ∩ S_i|/K + o(m/K) neighbours in S_i with level x + 1 in g. By (L1) each of these edges is put into g with probability (1 + o(1))K/(2M), independently. So with (B) there are typically |N(s) ∩ S_i|/(2M) + o(p) free edges in σ. By (c) at most 60ϱp edges to earlier classes are in σ, and none if i = 1. By (L1), (L2), (H4)

X_σ = |Fl(s) ∩ S|/(2M) + |N(s) ∩ T∖Z_{q(g)}|/(2ρM) + o(p) = |Fl(s)|/(2M) + o(p).

Here the v ∈ Sel(s) change X_σ by o(p) only: if v was chosen for an outer slot of a group g″ ≠ g, then given this its level in g is x + 1 with probability at most 3/K, independently for different v. So there are O(|Sel(s)|/K + L) = o(m/K) such v with this level, each with a term O(K/M). If (g, −) is outer, the v chosen for it have another level in g. Finally d(s) = |Fl(s)| + |N(s) ∩ S_i| + (the number of neighbours in earlier classes), and the last number is at most 2ϱm, and 0 if i = 1. With (3.2) we get |ξ_σ| ≤ 60ϱp + 2ϱm/(2M) + o(p) ≤ 100ϱp, and o(p) if i = 1.

(b) s has n′ ≥ 2M − 3M/K ≥ 1.9M inner slots. Let Ξ = max|ξ_σ|. Then |f| ≤ Ξ/(n′ − 2) ≤ Ξ/(1.8M). So by (3.4) w(v, σ) differs from 1/|A_s(v)| by at most |A_s(v)|·(2Ξ/(1.8M))·3K²/(β_im). With |A_s(v)| ≤ 2.1M/K this gives |e| ≤ 15MΞ/(β_im) ≤ 15(Ξ/p)/β_i. This is o(1) for i = 1 and at most 1500ϱ/β_i ≤ 0.15θ + o(1) for i ≥ 2.

(c) Let v be in a later class and σ = (g, ±) a slot of v. *Edges from outer slots.* Such edges are in σ only if φ_g(v) is a partner level of S_i. By (L2) at most |S_i|/K + o(m/K) vertices s ∈ S_i ∩ N(v) have the extreme level next to it. Each has chosen v with probability at most (p + 1)·2K/(β_im) by (3.3), independently given the levels. As |S_i| ≤ ϱβ_im, the mean number is at most 2ϱp + o(p). *Edges from inner slots.* At most |S_i|/K + o(m/K) vertices s ∈ S_i ∩ N(v) have the level that fits σ, and each puts sv there with probability at most 1.2/|A_s(v)| ≤ K/M. The mean number is at most ϱβ_im/M + o(p) ≤ 9ϱp + o(p). (B) gives (c). ∎

After all s ∈ S are treated, every edge of H is in exactly one group, and every slot σ = (g, ±) of every s ∈ S has exactly b_g(s) − τ_σ edges.

### 3.3. The loads in T

For t ∈ T active in g let in_g(t), out_g(t) be the numbers of edges in the slots (g, −), (g, +) of t. Let I_t be the number of the groups with 2 ≤ φ_g(t) ≤ K − 1. So I_t = (1 − o(1))ρM by (L4). For these groups choose k_{t,g} ∈ {⌊k_t/I_t⌋, ⌈k_t/I_t⌉} with the sum k_t. If φ_g(t) ∈ {1, K} let k_{t,g} = 0. Let

open_g^−(t) = p_g − in_g(t) − k_{t,g} − [t has a token in (g, −)],

and open_g^+(t) the same with out_g(t) and (g, +).

**Lemma 3.3.** *Typically for all t ∈ T and all g in which t is active, 0 ≤ open_g^±(t) ≤ p_g. If 3 ≤ φ_g(t) ≤ K − 2 and t has no token in g, then open_g^±(t) ≤ 6θm/M.*

Proof. Let x_t = (2ρP′ − d(t) − 2k_t)/(2ρ). By (H3)

(3.5) P′ = d(t)/(2ρ) + k_t/ρ + x_t, θm ≤ x_t ≤ (16/3)θm.

Let φ_g(t) = 1. Then in_g(t) = 0. Only vertices s ∈ S_3 have the level 2, and there their slot (g, −) is outer. So out_g(t) counts only edges from outer slots. By (L2) at most 3m/K vertices s ∈ S_3 have the level 2 in g, and each has chosen t with probability at most 2(p + 1)/(β_3υm). The mean is O(p/(υK)) = o(p). Here k_{t,g} = 0 and t has no token in g. The case φ_g(t) = K is the same.

Let 2 ≤ φ_g(t) = x ≤ K − 1. Consider (g, +). The slot (g, −) is the same. By Lemma 3.2(c) at most 60ϱp edges to S_1 ∪ S_2 are in it. If s ∈ S_3 ∩ N(t) has the level x + 1 ≤ K − 1, then its slot (g, −) is inner. So by (L2), (L1) and Lemma 3.2(b) the mean number of the edges to S_3 in the slot is at most

(|N(t) ∩ S_3|/K + o(m/K))(1 + θ/5 + o(1))K/(2ρM) ≤ d(t)/(2ρM) + θm/(5M) + o(p),

since d(t) ≤ 2ρP′ ≤ 2ρm by (H3). The choices are independent for different s. As 60ϱp ≤ 0.01θm/M, and k_{t,g} ≤ k_t/(ρM) + o(p) by k_t ≤ P′, (B) and (3.5) give

open_g^+(t) ≥ p − d(t)/(2ρM) − k_t/(ρM) − θm/(4M) − o(p) = (x_t − θm/4)/M − o(p) > 0.

Let 3 ≤ x ≤ K − 2 and let t have no token in g. At least |N(t) ∩ S_3|/K − o(m/K) vertices s ∈ S_3 ∩ N(t) have the level x + 1 in g. Given the levels, t ∈ Sel(s) has probability at most (3M/K)·2(p + 1)/(β_3υm) = O(1/(Kυ)) = o(1), independently for different s. So for all but o(m/K) of them t ∈ N″(s). As |N(t) ∩ S_3| ≥ d(t) − 2ϱm, the number of the edges in the slot is at least d(t)/(2ρM) − θm/(4M) − o(p). So open_g^+(t) ≤ (x_t + θm/4)/M + o(p) ≤ 6θm/M. ∎

### 3.4. Matchings

Let B_g be the bipartite multigraph with the sides {v^+ : v active in g} ∪ {ω^+} and {v^− : v active in g} ∪ {ω^−} and these edges: v^+u^− for each edge vu in g with φ_g(u) = φ_g(v) + 1; k_{v,g} edges v^+v^−; an edge v^+ω^− for each token of v in (g, +); an edge ω^+v^− for each token of v in (g, −). Then ω^+, ω^− and all s^+, s^− with s ∈ S have degree p_g, and t^± has degree p_g − open_g^±(t) for t ∈ T. So all degrees are at most p_g, and by Theorem KW B_g splits into p_g matchings with at least ⌊e(B_g)/p_g⌋ edges each. Each of them belongs to one colour of the group g.

Let 𝓜 be the matching of the colour i. Let K_i be the set of the v with v^+v^− ∈ 𝓜. Let F_i have the vertices v active in g with v ∉ K_i, and the arcs v → u for all v^+u^− ∈ 𝓜 with v ≠ u and v, u ≠ ω. Let v_i^+ be the vertex with (v_i^+)^+ω^− ∈ 𝓜, and v_i^− the vertex with ω^+(v_i^−)^− ∈ 𝓜. They exist, since ω^± have degree p_g. They are not in K_i. The level of v_i^+ is at most K/2 and the level of v_i^− is larger, so they are different. All in- and outdegrees in F_i are at most 1, and the levels grow along the arcs. So F_i is a union of disjoint directed paths, and no path leads from v_i^− to v_i^+. v_i^+ has no arc out and v_i^− has no arc in. So F_i′, which is F_i with v_i^+ → v_i^−, is also a union of disjoint directed paths.

(a) Every edge of H is in one group and one matching. (b) v is in Σ_g k_{v,g} = k_v of the sets K_i, and it has a_v tokens. (c) For s ∈ S the vertices s^+, s^− have degree p_g, so 𝓜 covers them. If s ∉ K_i, this gives an arc out and an arc in in F_i′. (d) The number of the components of F_i′ is the number of its vertices v without an arc in. For these v^− is not covered by 𝓜, so v ∈ T. The number of the uncovered v^− is at most Σ_t open_g^−(t)/p_g + 1. By Lemma 3.3, (3.1) and (L2) this is at most 6·8.1θN + 3υN + 2p + 3 ≤ 50θN. (e) t^− is not covered in exactly open_g^−(t) colours of the group g, and t^+ in open_g^+(t) colours. By Lemma 3.3 and (L4) the sum over all g is at most 2M·6θm/M + (3υM + 3)·2(p + 1) ≤ 13θm. ∎

## 4. Proof of the theorems

Let G be a graph on n vertices and P an integer. We call numbers a_v ∈ {0, 1, 2, 3} *admissible for P* if a_v ≡ d(v) (mod 2) and d(v) + a_v ≤ 2P for all v, and Σ a_v = 2P. This is (2.1) with C = V(G), W = ∅, m = n, apart from the bounds for P.

**Lemma 4.1.** *For all η ∈ (0, 1] and ℓ ≥ 1 there is n₂ such that the following holds. Let G be a graph on n ≥ n₂ vertices that is (η, ℓ; n)-linked through V(G), let P ∈ {⌊n/2⌋, ⌈n/2⌉}, and suppose that there are admissible numbers for P. Then there are admissible numbers a_v for P such that G is (4^{−ℓ−1}η, ℓ; n)-linked through B = {v : a_v ≥ 1 or d(v) = 2P}. So G splits into P paths.*

Proof. Choose the admissible a_v with the least sum Σ a_v². If there were u with a_u = 3 and v with a_v = 0, d(v) < 2P, then d(v) + 2 ≤ 2P by parity, and with a_u = 1, a_v = 2 we would have admissible numbers with a smaller sum of squares. So one of the two kinds does not exist. If no v has a_v = 0 and d(v) < 2P, then B = V(G), and we are done. Else all a_v ≤ 2. Let E_2 = {v : a_v = 2} and E = E_2 ∪ {v : a_v = 0, d(v) < 2P}. As Σ a_v = 2P ≥ n − 1 and all a_v ≤ 2, at most |E_2| + 1 vertices have a_v = 0. So |E| ≤ 2|E_2| + 1. Let E′ be a uniform random subset of E with |E_2| elements. Change the numbers on E to a_v = 2 on E′ and a_v = 0 on E∖E′. The sum is the same. Degrees in E are even, and those of the vertices with a_v = 0 in E are at most 2P − 2. So the new numbers are admissible. Now B ⊃ (V(G)∖E) ∪ E′, and |E′| ≥ (|E| − 1)/2. So Lemma 1.2(a) gives a choice of E′ as we want.

The last sentence is Theorem 2.1 for 4^{−ℓ−1}η and ℓ, with C = V(G), W = ∅ and ω = 1. The set B of Theorem 2.1 is our B. ∎

**Lemma 4.2.** *(a) There are admissible numbers for P = ⌈n/2⌉.*
*(b) Let n be odd and P = (n − 1)/2. There are admissible numbers for P, or there are more vertices of degree n − 1 than vertices of degree at most n − 3.*

Proof. In both cases we start with numbers b_v ∈ {0, 1, 2, 3}, b_v ≡ d(v), with d(v) + b_v ≤ 2P for all v, and lower them in steps of 2. The least sum that we can reach is the number o of the odd vertices. It is even and at most n, so o ≤ 2P (if n is odd, then o ≤ n − 1). So admissible numbers exist if Σ b_v ≥ 2P.

(a) Let b_v = 1 for odd d(v) and b_v = 2 for even d(v). If n is odd, d(v) + b_v ≤ n + 1 = 2P. If n is even, even degrees are at most n − 2, so d(v) + b_v ≤ n = 2P. The sum is 2n − o. It is at least 2P, since o ≤ n for even n and o ≤ n − 1 for odd n.

(b) Let h(v) = n − 1 − d(v) ≡ d(v) (mod 2), and let b_v be the largest number ≤ min(h(v), 3) with the parity of h(v). So d(v) + b_v ≤ n − 1 = 2P. Let n_0, n_1, n_2 be the numbers of the vertices with h(v) = 0, h(v) = 1, h(v) ≥ 2. If Σ b_v ≥ n − 1, we are done. If not, then n_1 + 2n_2 ≤ Σ b_v ≤ n − 2 = n_0 + n_1 + n_2 − 2, so n_0 ≥ n_2 + 2. ∎

**Proof of Theorem 1.** We may assume q ≤ 1. By Lemma 1.3 G is (η_0, ℓ; n)-linked through V(G), where η_0 and ℓ depend on q only. By Lemmas 4.1 and 4.2(a) p(G) ≤ ⌈n/2⌉. For even n this is ⌊n/2⌋. Let n be odd, and let G not be an odd semi-clique. In the first case of Lemma 4.2(b), Lemma 4.1 gives p(G) ≤ (n − 1)/2. In the second case Theorem OC gives it. ∎

**Proof of Theorem 2.** We may assume q ≤ 1. Take η_0 and ℓ as before. Let ε_1 be the constant ε of Theorem 2.1 for η_0/2 and ℓ, and let ε = min(ε_1, η_0/(4ℓ)). Let Φ be the set of the at most εn vertices with a_v = 0 and d(v) < 2P. By Lemma 1.1 with F = ∅ G is (η_0/2, ℓ; n)-linked through V(G)∖Φ, and this is the set B of Theorem 2.1 for C = V(G), W = ∅. As ε ≤ ε_1, all conditions of Theorem 2.1 hold (with ω = 1), and it gives the paths. ∎

**Proof of Corollary 3.** Every vertex of odd degree is an end of at least one path in every partition of E(G) into paths, and a path has two ends. So p(G) ≥ o/2. A vertex of degree d is on at least d/2 paths. So if some degree is larger than o, then p(G) > o/2.

Let no degree be larger than o. Take the ε of Theorem 2, but at most 1/2. Let P = o/2, and let a_v = 1 for odd d(v), a_v = 0 for even d(v). As o is even, odd degrees are at most o − 1, so d(v) + a_v ≤ 2P for all v. The sum is o = 2P, and (1/2 − ε)n ≤ (1 − ε)n/2 ≤ P ≤ n. At most n − o ≤ εn vertices have a_v = 0. So Theorem 2 gives o/2 paths. ∎

**Proof of Theorem 4.** Take η_0 and ℓ as before, η = 4^{−ℓ−1}η_0 and μ = η/(16ℓ) ≤ 1/16. A vertex of degree at least n − 2 has degree more than (1 − κ)n, for large n. So for odd n fewer than n/4 vertices have h(v) ≤ 1, in the notation of Lemma 4.2(b), and the second case there does not occur. So by Lemma 4.2 there are admissible numbers for P = ⌊n/2⌋ (part (a) for even n), and by Lemma 4.1 there are admissible numbers a_v for P such that G is (η, ℓ; n)-linked through B. Let k_v = (2P − d(v) − a_v)/2. If k_v < κn/4, then d(v) > n − 1 − 3 − κn/2 > (1 − κ)n. So at most μn vertices have k_v < κn/4. Proposition 2.3 with κ/4 for κ (we may assume κ ≤ 1), C = V(G) and W = ∅ gives the P paths. Its proof uses Lemma 2.2 (with Theorem KW) and Lovász's theorem, but not Theorem KO. ∎

*Remarks on Corollary 3.* If o ≥ n − 1, it is Lovász's theorem. With an error term it is contained in Theorem 1.11(i) of Girão, Granet, Kühn and Osthus. For lower-regular graphs with Δ(G) − δ(G) ≤ ηn, in particular if all degrees are at least (1 − η′)n, Case 1 of the proof of Theorem 5.1(i) of Glock, Kühn and Osthus gives it (for o ≥ Δ(G) it ends with exactly o/2 paths). If all degrees are at most (1 − κ)n for a fixed κ > 0, there is a shorter way than ours, which we only sketch and do not use. Put aside a random set U of vertices of odd degree and a sparse set of edges between U and the other vertices, correct some parities, and apply Theorem 2 of Wu and Peng to the graph without these edges and without the edges inside U. Put the edges that remain outside U into few further paths with links in U, and split what is left inside U with Lovász's theorem. For such graphs Theorem 1 follows too, since Theorem 1.11(i) of Girão, Granet, Kühn and Osthus gives fewer than n/2 paths if o < (1 − ε)n. So Section 2 is needed for graphs in which some degrees are nearly n and others are not.

## 5. Proof of Theorem OC

This section is copied from our earlier submission vdteta, so that nothing here depends on it. The letters have their own meaning in this section. H is the complement of G, d and d_H = n − 1 − d are the degrees in G and H, P = ⌊n/2⌋, and C(p, 2) = p(p − 1)/2. For odd n, G is not an odd semi-clique if and only if e(H) ≥ P. x ≈ y means ⌊y⌋ ≤ x ≤ ⌈y⌉. A loop adds 2 to the degree.

**Theorem BR** (Bahmanian and Rodger, J. Graph Theory 70, Theorem 1; arXiv 1710.03844, Theorem 1.1, of which we use this part). Let Γ be a multigraph with coloured edges and s(v) positive integers, s(v) = 1 only if v has no loop. Then each vertex v can be split into s(v) vertices v_i, without loops, so that for u ≠ v: (A2) in every colour deg v_i ≈ (deg v)/s(v); (A3) if s(v) ≥ 2, v_i and v_j, i ≠ j, are joined by ≈ (loops at v)/C(s(v), 2) edges; (A5) u_i and v_j are joined by ≈ (uv-edges)/(s(u)s(v)) edges; (A7) if in a colour (deg v)/s(v) is an even integer for all v, then the graph formed by the edges of this colour keeps its number of components.

n = 1 is trivial. Let n = 2P + 1 ≥ 3 and e(H) ≥ P. Let q, n₁ be the numbers of vertices with d_H = 0, 1. Let M = {v : d_H(v) ≥ 2}, m = |M| ≤ q, T = V∖M, p = |T| = q + n₁.

**Step 5.1.** p ≥ m and p + m is odd, so p ≥ m + 1 and p ≥ 2. Let c_v be the number of H-neighbours of v ∈ M in T, and k the number of edges of H inside T. Vertices of T have d_H ≤ 1, so Σ c_v + 2k = n₁, and c_x + c_y ≤ n₁ = p − q ≤ p − m for x ≠ y in M.

**Step 5.2.** *There are integers a_v ≡ d_H(v) (mod 2), 0 ≤ a_v ≤ min(d_H(v), d(v)), v ∈ M, with sum 2P − n₁.* Let b = min(d_H, d) on V and U = {v : d_H(v) > P}, f = |U|. If f = 0, then Σ_V b = 2e(H) ≥ 2P. If not, at least Σ_U (d_H(v) − f + 1) edges of H join U to V∖U, so Σ_V b ≥ Σ_U (d_H(v) − f + 1) + Σ_U (n − 1 − d_H(v)) = f(n − f) ≥ 2P, as U misses T. On T, b = d_H. So Σ_M b ≥ 2P − n₁. As d + d_H = 2P, b ≡ d_H. Lower the b(v) in steps of 2. The least sum is the number o of v ∈ M with d_H(v) odd, o ≡ Σ_M d_H ≡ n₁ ≡ 2P − n₁, and o ≤ m ≤ q + m = 2P − n₁ + 1. So o ≤ 2P − n₁, and 2P − n₁ is reached. Note a_v ≤ P.

**Step 5.3.** Write a word with a_v consecutive letters v for each v ∈ M, then n₁ letters z. The *pair* of colour i ≤ P consists of the letters i and i + P. As a_v ≤ P, no pair is {v, v}, v ∈ M. Each v ∈ M *skips* (d_H(v) − a_v)/2 chosen colours whose pair does not contain v. There are P − a_v such colours, enough since a_v ≤ d(v).

**Step 5.4.** Now z is a new vertex. Class i starts with the edges zv for the letters v ∈ M in the pair of colour i. Colour the edges of G[M] one by one, so that in every class each v ∈ M has degree at most 2, degree 0 if it skips the class, and no cycle appears. *This never gets stuck.* Let xy be next, and let W_i(x) be 2 if x skips i, and otherwise the degree of x in class i. If colour i is excluded, then W_i(x) = 2 or W_i(y) = 2 or class i has a path from x to y, so W_i(x) + W_i(y) ≥ 2. But Σ_i W_i(x) ≤ (d_H(x) − a_x) + a_x + d_{G[M]}(x) − 1 = m − 2 + c_x. So at most (2m − 4 + c_x + c_y)/2 ≤ (p + m − 4)/2 < P colours are excluded. In the end class i consists of g_i ≤ m + 1 ≤ p disjoint paths (single vertices included) that cover z and all v ∈ M not skipping i.

**Step 5.5.** Let Γ have the vertices M ∪ {z, w}. Colour 0: H[M], c_v edges vw for v ∈ M, k loops at w. Colour i ≥ 1: class i, 2 − (degree of x in class i) edges xw for every covered x, and p − g_i loops at w. So in colour i ≥ 1 all covered x have degree 2, and w has degree 2p. For v ∈ M there are 2(P − (d_H(v) − a_v)/2) − a_v − d_{G[M]}(v) = 2P − (m − 1 + c_v) = p − c_v edges vw in colours ≥ 1, so p in total. There are n₁ ≤ p edges zw. So Σ_i 2g_i = Σ_M (p − c_v) + n₁ = mp + 2k, and w has k + Pp − (mp + 2k)/2 = C(p, 2) loops.

Apply BR with s(w) = p and s = 1 elsewhere. By (A3) and (A5) the w_j are joined to each other and to each v ∈ M by exactly one edge, and to z by at most one. In colour 0, deg w = n₁ ≤ p, so each w_j has degree ≤ 1. So colour 0 becomes a copy of H on M ∪ {w_j}, and the colours i ≥ 1 without z form a copy of G. Colour i ≥ 1 was connected, since each path of class i is joined to w. By (A7) and (A2) it is now one cycle, through z and w_1, …, w_p, p ≥ 2. Without z it is a path. These P paths partition G. ∎

## 6. Proof of the consequence of Lovász's theorem

We prove a little more: *if at most one vertex of a graph G has positive even degree, then G splits into paths such that every vertex of odd degree is an end of exactly one of them, and no other vertex is an end.* If at most one of the N vertices has even degree, these are N′/2 = ⌊N/2⌋ paths, where N′ is the number of the odd vertices.

The statement is due to Lovász. We did not open his paper and do not know how close the proof below is to his. We learned the induction from the Lean files of I. A. Shaik (github.com/shaikidris/gallai-two-exception, Gallai/Inputs/LovaszDirect.lean), where the same statement is proved. In this section a path has at least one edge.

**Lemma 6.1.** *Let yx_0 be an edge of a graph Γ, and let 𝒟 be a partition of E(Γ)∖{yx_0} into paths. Suppose that x_0 and every other neighbour of y in Γ is an end of a path in 𝒟. Then Γ splits into |𝒟| paths such that x_0 is an end of one path less than in 𝒟, y is an end of one path more, and nothing changes at the other vertices.*

Proof. For each neighbour x of y choose a path Q(x) in 𝒟 with the end x. If y is on Q(x), let x⁺ be the neighbour of y on Q(x) on the side of x (x⁺ = x is possible). The edge yx⁺ is in 𝒟, so x⁺ is a neighbour of y and x⁺ ≠ x_0. The map x ↦ x⁺ is injective: the edge yx⁺ is on only one path Q of 𝒟, and x is the end of Q on the side of x⁺, seen from y. So in the sequence x_0, x_1 = x_0⁺, x_2 = x_1⁺, … no vertex appears twice. So it stops at some x_h such that y is not on Q(x_h).

For every i < h replace the edge yx_{i+1} in Q(x_i) by yx_i. The part of Q(x_i) from y to x_i, which was y x_{i+1} … x_i, becomes y x_i … x_{i+1}, with the same vertices. So we get again a path, with x_{i+1} in place of x_i as an end. If Q(x_i) = Q(x_j) for some i ≠ j, then x_i and x_j are its two ends and y is between them (or there would be only one side), so the two changes do not touch each other. Finally add the edge x_hy to Q(x_h), which is none of the changed paths, since y is not on it. In place of yx_1, …, yx_h the new paths use yx_0, …, yx_h. The vertex x_0 loses one end, each x_i with 0 < i < h gains one and loses one, x_h (if h > 0) gains one and loses one, and y gains one. ∎

*Proof of the statement.* By induction on Σ_v max(0, d(v) − 1). If this is 0, all components are single vertices and single edges, and the edges are the paths.

*There is a vertex x of positive even degree.* Let y be a neighbour of x. So d(y) is odd. In G − xy the vertex x has odd degree and y is the only vertex that can have positive even degree. By induction G − xy splits into paths with one end at each odd vertex and no others. All neighbours of y in G have odd degree in G − xy. So Lemma 6.1 with x_0 = x applies. After it x is an end of no path and y of one.

*All degrees are odd or 0, and d(x) ≥ 3 for some x.* Let y be a neighbour of x. Remove the edge xy, and add a new vertex w and the edge wy. Now x is the only vertex of positive even degree, and the sum has become smaller. By induction the new graph splits into paths with one end at each odd vertex and no others. Let W be the path with the end w. It begins with the edge wy. If W is only this edge, replace it by the edge xy. Then x and y are ends of one path each, and we are done. If not, remove w from W. This gives a partition of G − xy into paths, in which y is an end of two paths, x of none, and each other odd vertex of one. By Lemma 6.1 with x in place of y and x_0 = y we get the paths for G: the other neighbours of x are odd, so each is an end. After it x and y are ends of one path each. ∎
