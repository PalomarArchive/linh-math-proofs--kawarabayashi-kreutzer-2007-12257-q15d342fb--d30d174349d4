# A Polynomial Half-Integral Erdős–Pósa Theorem for Directed Odd Cycles

- **Author:** Linh V. H. Le (`Unaffiliated, USA`, ORCID `0009-0009-4743-5806`)
- **Repository:** <https://github.com/linh-math-proofs/kawarabayashi-kreutzer-2007-12257-q15d342fb>
- **Source problem:** arXiv:2007.12257
- **Zenodo DOI:** <https://doi.org/10.5281/zenodo.25033788>
- **Palomar Registry (Lean-verified):** [PALOMAR-2026-12-18-000166](https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000166&version=1)
- **Canonical files:** [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) · [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) · [`CITATION.cff`](CITATION.cff)

---
## Abstract

We answer Question~2 of Kawarabayashi, Kreutzer, Kwon, and Xie (*J.\ Combin.\ Theory Ser.\ B* **172** (2025), 115--145; arXiv:2007.12257) affirmatively: there exists an absolute constant $C > 0$ such that every finite loopless directed graph $G$ and every positive integer $k$ admit either a half-integral packing of $k$ simple directed odd cycles with pairwise distinct vertex sets (each vertex belongs to at most two cycles), or a directed odd cycle transversal of size at most $C k^{29}(\log_2(k+2))^{14}$ (for $k \ge 2$, and $0$ for $k = 1$), hence $O(k^{30})$. Our proof bypasses the Directed Grid Theorem completely, combining a superadditive separation reduction, a collapsed ear-walkage strong bramble theorem, and a two-phase Menger and directional arc-pruning argument in the bipartite double cover $G \times \Ktwo$.

## Introduction

Erd\H{o}s and P\'osa~\cite{ErdosPosa1965} proved that every undirected graph either contains $k$ vertex-disjoint cycles or admits a feedback vertex set of size $O(k \log k)$. For undirected odd cycles, integral packing fails to bound the transversal number because of Escher walls (Lov\'asz and Schrijver; see~\cite{Thomassen1988}), yet Reed~\cite{Reed1999} restored duality for *half-integral* packings, where every vertex lies in at most two cycles; combining Reed's theorem with Chuzhoy and Tan~\cite{ChuzhoyTan2021} and Kawarabayashi, Thomas, and Wollan~\cite{KawarabayashiTW2020} yields a polynomial bound.

In directed graphs, Reed, Robertson, Seymour, and Thomas~\cite{ReedRST1996} settled Younger's conjecture for all directed cycles with a non-elementary bound; Masa\v{r}\'{\i}k, Muzi, Pilipczuk, Rz\k{a}\.{z}ewski, and Sorge~\cite{MasarikMPRS2022} proved polynomial quarter- and half-integral bounds for directed cycles; and Gorsky, Kawarabayashi, Kreutzer, and Wiederrecht~\cite{GorskyKKW2024} established a quarter-integral Erd\H{o}s--P\'osa theorem for directed even cycles. For directed odd cycles, Kawarabayashi, Kreutzer, Kwon, and Xie~\cite[Theorem~1.2]{KawarabayashiKKX2025} proved a half-integral Erd\H{o}s--P\'osa theorem whose bound $f(i) \le 96 f_{\mathrm{wall}}^2(2^{34} i^6 + 4 i f(i-1))$ inherits an exponential tower from the Directed Grid Theorem of Kawarabayashi and Kreutzer~\cite{KawarabayashiKreutzer2015}. In Section~6 of~\cite{KawarabayashiKKX2025} they asked (Question~2):
\begin{quote}
*Is there a polynomial function $f \colon \N \to \R$ such that for every directed graph $G$ and every positive integer $k$, $G$ contains a half-integral packing of $k$ directed odd cycles, or a set of at most $f(k)$ vertices meeting all directed odd cycles?*
\end{quote}
As they noted in Section~1, resolving this requires either a polynomial Directed Grid Theorem or a wall-free method. We take the second route.

**Theorem.** 
There exists an absolute constant $C > 0$ such that for every finite directed graph $G$ (without loops or parallel arcs; antiparallel arcs allowed) and every positive integer $k$, either $G$ contains a half-integral packing of $k$ simple directed odd cycles with pairwise distinct vertex sets (every vertex of $G$ belongs to at most $2$ of the $k$ cycles), or $G$ contains a set of at most $F(k)$ vertices intersecting every directed odd cycle of $G$, where
\[
F(1) = 0 \qquad \text{and} \qquad F(k) = C k^{29} (\log_2(k + 2))^{14} \quad (k \ge 2).
\]
In particular, setting the degree-$30$ polynomial $f(k) = 3 C \bigl(\frac{14}{e \ln 2}\bigr)^{14} k^{30}$, we have $F(k) \le f(k)$ for every positive integer $k$.

**Remark.** 
In~\cite[Section~2]{KawarabayashiKKX2025}, a half-integral packing of $k$ directed odd cycles is an indexed family $(C_1, \dots, C_k)$ of simple directed odd cycles such that every vertex lies in at most two of them. In any such family $\{O_1, \dots, O_m\}$ of congestion at most~$2$, at most two indices can share the same non-empty vertex set $V(O_i)$, so whenever $m \ge 2k - 1$ we retain at least $\lceil (2k-1)/2 \rceil = k$ cycles with pairwise distinct vertex sets. Because Theorem~(thm:main) already yields $k$ cycles with pairwise distinct vertex sets, it establishes the polynomial bound under the indexed, distinct-cycle, and distinct-vertex-set conventions simultaneously.

**Remark.** 
The companion Lean formalization (`KawarabayashiKreutzer2007.main\_target`, verified using only Lean's standard axioms) proves the existence of a uniform real polynomial bound $f$ for *indexed* half-integral packings, settling Question~2 of~\cite{KawarabayashiKKX2025} affirmatively in full generality; it proves elementary polynomial versions of its graph-theoretic ingredients internally rather than importing optimal constants. The sharpened explicit bound $C k^{29}(\log_2(k+2))^{14} \le O(k^{30})$, the strengthening to pairwise distinct vertex sets in Theorem~(thm:main), and the counting equivalence in Remark~(rem:conventions) are proved in prose in this note and are not mechanized in Lean.

### Proof architecture and imported ingredients

Our proof avoids directed grids completely and imports five published results: Menger's theorem~\cite{Menger1927}, Kawarabayashi and Kreutzer's bramble-path lemma~\cite[Lemma~4.3]{KawarabayashiKreutzer2015}, the clique-minor density theorem of Kostochka~\cite{Kostochka1984} and Thomason~\cite{Thomason1984}, Reed and Wood's multipartite independent transversal lemma~\cite[Lemma~4.3]{ReedWood2012}, and the bipartite segment partitioning lemma of Masa\v{r}\'{\i}k et al.~\cite[Lemma~15]{MasarikMPRS2022}. Five stages close Theorem~(thm:main):
(1)~Section~(sec:step1) exploits strict convexity of $x \mapsto x^{c+1}$ to replace the tower-generating induction of~\cite{KawarabayashiKKX2025} by a single factor of $3k$, reducing to digraphs with a robust unique-giant property $(\star_k)$ against cuts of size $s(k) = C_0 k^{28}(\log_2(k+2))^{14}$.
(2)~Section~(sec:step2) sharpens~\cite[Lemma~1.3]{KawarabayashiKKX2025} under $(\star_k)$ to extract a simple path $P$ and a well-linked set $A \subseteq V(P)$ of size $p = p(78k)$ linked in both directions to every majority subset of a minimum transversal $T$.
(3)~Section~(sec:step3), building on the constant-congestion brambles of Masa\v{r}\'{\i}k, Pilipczuk, Rz\k{a}\.{z}ewski, and Sorge~\cite{MasarikPRS2022} and the walkage formalism of Campos, Lopes, Nogueira, and Sau~\cite{CamposLNS2026}, collapses the spine overhead to $p(w) = O(w^{14}(\log_2(w+2))^7)$ via linearized cycle untangling, finite-averaging subset selection, and an ear-walkage $K_w$-minor construction producing a congestion-$2$ strong bramble of size $78k$ whose bags all meet $A$.
(4)~Section~(sec:step4) sieves out disjoint odd triples to leave $72k$ bags whose subgraph union $U$ is bipartite and tethered to every giant component after fewer than $18k$ deletions.
(5)~Section~(sec:step5) runs a two-phase Menger argument in the bipartite double cover $D = G \times \Ktwo$ separated by bramble-minimal shortening and two directional arc-pruning rules, closing $2k$ odd directed walks of vertex congestion at most~$2$.

### Notation and conventions

For standard digraph notions---directed separations and their order, linkages, well-linked sets, and strong brambles (families $\cB$ of pairwise intersecting non-empty strongly connected subgraphs, with size $|\cB|$, order, and vertex congestion)---we follow~\cite[Section~2]{KawarabayashiKKX2025}. Throughout, $G = (V(G), E(G))$ is a finite simple loopless digraph (antiparallel arcs allowed), $[m] = \{1, \dots, m\}$, and logarithms $\log_2$ are base~$2$. A directed walk $W$ has endpoints $\st(W)$, $\en(W)$, vertex set $V(W)$, and concatenation $W \cdot W'$ when $\en(W) = \st(W')$. Recall that every closed directed odd walk contains a simple directed odd cycle on a subset of its vertices, and a strongly connected digraph is bipartite (admits a proper $2$-coloring $c \colon V \to \{0, 1\}$) if and only if it contains no directed odd cycle.

A *directed odd cycle transversal* (DOCT) of $G$ is a set $S \subseteq V(G)$ meeting every directed odd cycle of $G$; we write $\tau(G)$ for the minimum size of a DOCT and $\nu_2(G)$ for the maximum size of a congestion-$2$ family of simple directed odd cycles with pairwise distinct vertex sets. The *bipartite double cover* $D = G \times \Ktwo$ has vertex set $V(G) \times \{0, 1\}$, arcs $((u, i), (v, 1 - i))$ for $(u, v) \in E(G)$ and $i \in \{0, 1\}$, and projection $\pi(v, i) = v$; whenever $K$ is strongly connected and non-bipartite, $K \times \Ktwo$ is strongly connected. For an undirected graph $H$, its *degeneracy* is $\degen(H) = \max_{\emptyset \neq H' \subseteq H} \delta(H')$ ($0$ if $V(H) = \emptyset$). For a family (or tagged disjoint union $\bigsqcup_a \cF_a$) $\cF$ of non-empty subgraphs or walks in $G$, $I(\cF)$ denotes its undirected *intersection graph* joining distinct $F, F' \in \cF$ whenever $V(F) \cap V(F') \neq \emptyset$.

## Superadditive Separation Reduction

To break the tower-generating outer induction $f(k) \le \operatorname{poly}(f(k-1))$ of~\cite{KawarabayashiKKX2025}, we exploit strict convexity of $x \mapsto x^{c+1}$: splitting a minimum counterexample into two or more non-bipartite strong components saves enough transversal budget to absorb any vertex cut of size $s(k) = \Theta(F(k)/k)$.

**Lemma.** 
Let $c \ge 1$ and $C_0 \ge 1$ be real constants, and let $L \colon \N^+ \to [1, \infty)$ be non-decreasing. Define
\[
s(k) = C_0 k^c L(k), \qquad F(1) = 0, \qquad F(k) = 3 C_0 k^{c+1} L(k) \quad (k \ge 2).
\]
Suppose that for every integer $k \ge 2$, every digraph $G$ satisfying property $(\star_k)$ below has $\nu_2(G) \ge k$:
\begin{quote}
$(\star_k)$: $G$ has a minimum DOCT $T$ of size $|T| = \tau(G) > F(k)$ such that for every $X \subseteq V(G)$ with $|X| \le s(k)$, the digraph $G - X$ has a unique non-bipartite strong component $C_X$, and $|T \cap V(C_X)| \ge |T| - |X| > |T|/2$.
\end{quote}
Then for every integer $k \ge 1$ and every digraph $G$, $\nu_2(G) < k$ implies $\tau(G) \le F(k)$.

**Proof.** 
We induct on $k \ge 1$. For $k = 1$, $\nu_2(G) < 1$ implies that $G$ has no directed odd cycle, so $\tau(G) = 0 = F(1)$.

Let $k \ge 2$, assume the claim for all $1 \le k' < k$, and suppose for contradiction that some digraph $G$ satisfies $\nu_2(G) \le k - 1$ and $\tau(G) > F(k)$. Fix a minimum DOCT $T$ of $G$, so $|T| = \tau(G) > F(k)$. To check $(\star_k)$, take any $X \subseteq V(G)$ with $|X| \le s(k)$ and let $C_1, \dots, C_r$ be all non-bipartite strong components of $G - X$. Every directed odd cycle of $G - X$ lies inside some $C_i$, giving $\tau(G) \le |X| + \sum_{i=1}^r \tau(C_i)$.

If $r = 0$, then $\tau(G) \le |X| \le s(k) < 3k s(k) = F(k)$, a contradiction.

Suppose next that $r \ge 2$, and set $a_i = \nu_2(C_i) \ge 1$ for $i \in [r]$. Because $C_1, \dots, C_r$ are pairwise vertex-disjoint, uniting optimal distinct-vertex-set half-integral packings across $C_1, \dots, C_r$ yields $\sum_{i=1}^r a_i \le \nu_2(G) \le k - 1$. This rules out $k = 2$. For $k \ge 3$, each $i \in [r]$ satisfies $2 \le a_i + 1 \le k - 1 < k$. Applying the induction hypothesis to each $C_i$ (as $\nu_2(C_i) < a_i + 1$) and monotonicity $L(a_i + 1) \le L(k)$ gives
\[
\tau(G) \le s(k) + \sum_{i=1}^r F(a_i + 1) \le C_0 L(k) \!\left(k^c + 3 \sum_{i=1}^r (a_i + 1)^{c+1}\right).
\]
Increasing $a_1$ until $\sum_{i=1}^r a_i = k - 1$ only raises the sum, and by strict convexity of $x \mapsto x^{c+1}$ on $[0, \infty)$, shifting $(a_i, a_j) \mapsto (a_i + 1, a_j - 1)$ whenever $a_i \ge a_j \ge 2$ strictly increases $(a_i + 1)^{c+1} + (a_j + 1)^{c+1}$. Hence
\[
\sum_{i=1}^r (a_i + 1)^{c+1} \le g(r) := (k - r + 1)^{c+1} + (r - 1) 2^{c+1}.
\]
Because $g''(r) = c(c+1)(k - r + 1)^{c-1} > 0$ on $[2, k - 1]$, $g$ attains its maximum on $[2, k - 1]$ at an endpoint. At $r = 2$, using $(1 - 1/k)^c \le 1 - 1/k$ and $(2/k)^c \le 2/k$ (for $k \ge 3$ and $c \ge 1$),
\begin{align*}
k^{c+1} - g(2)
  &= k^c \!\left(k - (k - 1)\!\left(1 - \frac{1}{k}\right)^c - 2\!\left(\frac{2}{k}\right)^c\right) \\
  &\ge k^c \!\left(k - \frac{(k - 1)^2}{k} - \frac{4}{k}\right) = \left(2 - \frac{5}{k}\right) k^c \ge \frac{1}{3} k^c.
\end{align*}
At $r = k - 1$, $k = 3$ reduces to $r = 2$, while for $k \ge 4$ we have $(2/k)^c \le 2/k$ and $k - 4 + 4/k \ge 1$, so
\[
k^{c+1} - g(k - 1) = k^c \!\left(k - 2(k - 1)\!\left(\frac{2}{k}\right)^c\right) \ge k^c \!\left(k - 4 + \frac{4}{k}\right) \ge k^c > \frac{1}{3} k^c.
\]
In both cases $k^c + 3 g(r) \le 3 k^{c+1}$, forcing $\tau(G) \le 3 C_0 k^{c+1} L(k) = F(k)$, a contradiction.

Thus $r = 1$, so $G - X$ has a unique non-bipartite strong component $C_X$. Since $X \cup (T \cap V(C_X))$ is a DOCT of $G$, minimality of $T$ and $|T| > F(k) = 3k s(k) \ge 6 s(k)$ give
\[
|T \cap V(C_X)| \ge |T| - |X| \ge |T| - s(k) > \frac{5}{6} |T| > \frac{|T|}{2}.
\]
Hence $G$ satisfies $(\star_k)$, so our hypothesis gives $\nu_2(G) \ge k$, contradicting $\nu_2(G) \le k - 1$.

## A Well-Linked Path Spine Linked to $T$

Under $(\star_k)$, the giant non-bipartite components $C_X$ form a high-order strong bramble whose bags all capture a strict majority of $T$. Slicing a bramble-hitting path greedily into $2p$ consecutive sub-brambles of order~$p$ adapts~\cite[Lemma~1.3, proved in Section~4]{KawarabayashiKKX2025}, tightening the order requirement from $2p(p+1)$ to $2p^2$ while simultaneously certifying bidirectional linkages to every majority subset of $T$.

**Lemma.** 
Let $p \ge 1$ be an integer, and suppose $G$ satisfies $(\star_k)$ with $s(k) \ge 2p^2$. Then there exist a simple directed path $P$ in $G$ and a subset $A \subseteq V(P)$ of size $|A| = p$ such that $A$ is well-linked in $G$, and for every $Z \subseteq T$ with $|Z| \ge |T|/2$, there exist a linkage of order $p$ from $A$ to $Z$ and a linkage of order $p$ from $Z$ to $A$ in $G$.

**Proof.** 
Set $\cB_T = \{C_X : X \subseteq V(G),\; |X| < 2p^2\}$. Since $2p^2 - 1 < s(k)$, property $(\star_k)$ ensures that every $C_X \in \cB_T$ is strongly connected with $|T \cap V(C_X)| > |T|/2$; hence any two bags intersect inside $T$, so $\cB_T$ is a strong bramble, and its order is at least $2p^2$ because every set $Y$ of size less than $2p^2$ misses $C_Y \in \cB_T$.

By the bramble-path lemma of Kawarabayashi and Kreutzer~\cite[Lemma~4.3]{KawarabayashiKreutzer2015} (see also~\cite[Lemma~4.1]{KawarabayashiKKX2025}), there is a simple directed path $P$ meeting every bag of $\cB_T$. Extending a subpath of $P$ by one vertex raises the order of the sub-bramble of bags meeting it by at most~$1$ (as that single vertex covers all newly met bags). We therefore greedily extract $2p$ pairwise vertex-disjoint consecutive non-empty subpaths $P_1, \dots, P_{2p}$ along $P$ (with $\st(P_{i+1})$ immediately following $\en(P_i)$ on $P$) and sub-brambles $\cB_1, \dots, \cB_{2p} \subseteq \cB_T$ such that each $\cB_i$ consists of all bags of $\cB_T$ avoiding $\bigcup_{j < i} V(P_j)$ and meeting $V(P_i)$, and has order exactly~$p$. Indeed, after step $i < 2p$, any cover of $\cB_T \setminus \bigcup_{j \le i} \cB_j$ together with minimum covers of $\cB_1, \dots, \cB_i$ covers $\cB_T$, leaving remaining order at least $2p^2 - i p \ge p$; scanning along $P$ after $P_i$ until the order of newly met bags first hits $p$ defines $P_{i+1}$ and $\cB_{i+1}$.

Put $a_i = \st(P_{2i})$ for $i \in [p]$ and $A = \{a_1, \dots, a_p\}$. Both $\{V(P_{2i})\}_{i=1}^p$ and $\{V(P_{2j-1}) \cup \{a_j\}\}_{j=1}^p$ consist of $p$ pairwise disjoint sets, and $P$ has an arc from $\en(P_{2j-1})$ to $a_j$ for every $j \in [p]$.

To verify that $A$ is well-linked, take $X, Y \subseteq A$ with $|X| = |Y| = q \le p$, and suppose a directed separation $(C, D)$ has $X \subseteq C$, $Y \subseteq D$, and $|C \cap D| < q$. By pigeonhole, some $a_i \in X$ has $V(P_{2i}) \cap (C \cap D) = \emptyset$ and some $a_j \in Y$ has $(V(P_{2j-1}) \cup \{a_j\}) \cap (C \cap D) = \emptyset$. Since $|C \cap D| < q \le p$ and $\cB_{2i}, \cB_{2j-1}$ each have order $p$, we pick bags $B_1 \in \cB_{2i}$ and $B_2 \in \cB_{2j-1}$ avoiding $C \cap D$. Then $B_1 \cup B_2$ is strongly connected, so walking from $a_i \in X \setminus D$ along $P_{2i}$ into $B_1 \cup B_2$ and out along $P_{2j-1}$ to $a_j \in Y \setminus C$ produces a path from $C \setminus D$ to $D \setminus C$ in $G - (C \cap D)$, a contradiction. Menger's theorem~\cite{Menger1927} yields the required linkage.

For any $Z \subseteq T$ with $|Z| \ge |T|/2$, if a separation $(C, D)$ satisfies $A \subseteq C$, $Z \subseteq D$, and $|C \cap D| < p$, pick $i \in [p]$ with $V(P_{2i}) \cap (C \cap D) = \emptyset$ and $B \in \cB_{2i}$ avoiding $C \cap D$. Since $a_i \in C \setminus D$ reaches $B$ along $P_{2i}$ and $B$ is strongly connected in $G - (C \cap D)$, we get $V(B) \subseteq C \setminus D$, forcing $V(B) \cap Z = \emptyset$, contradicting $|V(B) \cap T| > |T|/2$ and $|Z| \ge |T|/2$. Symmetrically, any separation $(C, D)$ with $Z \subseteq C$, $A \subseteq D$, and $|C \cap D| < p$ avoids $V(P_{2j-1}) \cup \{a_j\}$ and some $B \in \cB_{2j-1}$, forcing $V(B) \subseteq D \setminus C$ and again contradicting $V(B) \cap Z \neq \emptyset$. Menger's theorem supplies both linkages.

## Congestion-$2$ Strong Brambles via Ear-Walkages

We now convert a well-linked set $A$ on a simple directed path $P$ into a congestion-$2$ strong bramble whose bags all meet $A$, with spine size $p(w) = O(w^{14}(\log_2(w+2))^7)$. We build on the constant-congestion brambles of Masa\v{r}\'{\i}k, Pilipczuk, Rz\k{a}\.{z}ewski, and Sorge~\cite{MasarikPRS2022} and the walkage framework of Campos, Lopes, Nogueira, and Sau~\cite{CamposLNS2026}, introducing three collapses---linearized cycle untangling, finite-averaging subset selection, and an ear-walkage $K_w$-minor construction---that eliminate the strong-system recursion of~\cite{CamposLNS2026} and reduce the spine exponent from~$48$ to~$14$.

### Imported black boxes and dense closed-walk brambles

We record our three published extremal graph theory ingredients once in local notation.

**Proposition (Kostochka~{\cite{Kostochka1984}}, Thomason~{\cite{Thomason1984}}).** 
There exists an absolute constant $c_0 \ge 1$ such that every non-empty undirected graph of average degree at least $c_0 \, t \sqrt{\log_2(t + 1)}$ contains $K_t$ as a minor.

**Proposition (Reed and Wood~{\cite[Lemma~4.3).** {ReedWood2012}}]
Set $\ell_T(d, r) = \max(1, \lceil 4 e (r - 1) d \rceil)$ for integers $d \ge 0$ and $r \ge 1$. Let $H$ be an undirected graph partitioned into $r$ independent sets $V_1, \dots, V_r$ of size at least $\ell_T(d, r)$ with $\degen(H[V_i \cup V_j]) \le d$ for all distinct $i, j \in [r]$. Then $H$ contains an independent set $\{v_1, \dots, v_r\}$ with $v_i \in V_i$ for each $i \in [r]$.

Note that the cases $r = 1$ and $d = 0$ of Proposition~(prop:reed-wood) are trivial, while $r \ge 2$ and $d \ge 1$ match~\cite[Lemma~4.3]{ReedWood2012} verbatim; in every application below, each $V_i$ is a walkage (pairwise vertex-disjoint walks), hence automatically an independent set in the tagged intersection graph.

**Proposition (Masa\v{r}\'{\i}k et al.~{\cite[Lemma~15).** {MasarikMPRS2022}}]
For integers $s, r \ge 1$, set $d_P(s, r) = 2^9 s r = 512 s r$. Let $H$ be a bipartite graph with linearly ordered bipartition classes $X = (x_1, \dots, x_a)$ and $Y = (y_1, \dots, y_b)$. If $\delta(H) \ge d_P(s, r)$, then there exist pairwise disjoint contiguous segments $X_1, \dots, X_s$ of $X$ and pairwise disjoint contiguous segments $Y_1, \dots, Y_s$ of $Y$ such that $H[X_i \cup Y_i]$ has average degree at least $r$ for every $i \in [s]$.

We also record the spine-tracking version of the dense closed-walk bramble lemma of Masa\v{r}\'{\i}k et al.~\cite[Lemma~3.1]{MasarikPRS2022}.

**Lemma.** 
With $c_0 \ge 1$ from Proposition~(prop:kostochka), define
\[
d_K(t) = \max\!\left(2,\; \left\lceil c_0 \, t \sqrt{\log_2(t + 1)} \right\rceil\right) \qquad (t \ge 1).
\]
Let $G$ be a digraph, $A \subseteq V(G)$, and $\cZ$ be a family of closed directed walks in $G$ of congestion at most $c$ such that $V(Z) \cap A \neq \emptyset$ for every $Z \in \cZ$. If $\degen(I(\cZ)) \ge d_K(t)$, then $G$ contains a strong bramble $\cB_0$ of size $t$ and congestion at most $c$ such that $V(B) \cap A \neq \emptyset$ for every $B \in \cB_0$.

**Proof.** 
Pick a non-empty subgraph of $I(\cZ)$ of minimum (hence average) degree at least $d_K(t)$, which is at least $c_0 t \sqrt{\log_2(t+1)}$. By Proposition~(prop:kostochka), $I(\cZ)$ contains $K_t$ as a minor with pairwise disjoint non-empty branch sets $\cZ_1, \dots, \cZ_t \subseteq \cZ$. Setting $B_i = \bigcup_{Z \in \cZ_i} Z$ gives $t$ strongly connected, pairwise intersecting subgraphs meeting $A$ of congestion at most~$c$.

### Walkages, linearized untangling, and the bowtie lemma

Fix a digraph $G$ and $A \subseteq V(G)$. A *walkage* $\cW = \{W_1, \dots, W_w\}$ is a family of pairwise vertex-disjoint directed walks in $G$; it is *closed* if every $W_i$ is closed, *meets $A$* if $V(W_i) \cap A \neq \emptyset$ for all $i \in [w]$, and is *$\ell$-linked inside $A$* if each $W_i$ contains a set $A_i \subseteq V(W_i) \cap A$ of size at least $\ell$ with $\bigcup_{i=1}^w A_i$ well-linked.

A *threaded walkage* $(\cW, \cT)$ on $\cW = \{W_1, \dots, W_\ell\}$ ($\ell \ge 1$) consists of a walkage $\cT = \{T_1, \dots, T_{\ell-1}\}$ ($\cT = \emptyset$ if $\ell = 1$) with $\st(T_i) = \en(W_i)$ and $\en(T_i) = \st(W_{i+1})$ for all $i \in [\ell - 1]$; write $\cW(i, j) = W_i \cdot T_i \cdot W_{i+1} \cdots T_{j-1} \cdot W_j$ for $1 \le i \le j \le \ell$. The pair $(\cW, \cT)$ is *untangled* if each $T_i$ meets $\bigcup_{r=1}^\ell V(W_r)$ only inside $V(W_i) \cup V(W_{i+1})$, and $\cW$ is *untangled* if it admits an untangled threading. A walkage $\cW = \{W_1, \dots, W_\ell\}$ is *$c$-cyclic* if there exist closed walks $\cZ = \{Z_1, \dots, Z_\ell\}$ of congestion at most $c$ with each $Z_i$ containing $W_i$ as a contiguous subwalk, and *cyclic* when $c = 1$; it is *structured* if it is cyclic or untangled.

Part~(3) of the next lemma is the geometric core of our ear-walkage collapse: pairing each odd-indexed walk with its outgoing thread turns an untangled linkage from $W_i$ to $W_j$ into an untangled family of *ears* starting and ending in $W_i$ while visiting $W_j$.

**Lemma.** 
Let $(\cW, \cT)$ be an untangled threaded walkage on $\cW = \{W_1, \dots, W_\ell\}$.

- For any $1 \le a_1 \le b_1 < a_2 \le b_2 < \dots < a_m \le b_m \le \ell$, $\{\cW(a_j, b_j)\}_{j=1}^m$ is a walkage; if $b_j + 1 = a_{j+1}$ for all $j \in [m - 1]$, it is untangled with threads $\{T_{b_j}\}_{j=1}^{m-1}$.

- Every subwalkage $\cW' = \{W_{b_1}, \dots, W_{b_m}\} \subseteq \cW$ ($1 \le b_1 < \dots < b_m \le \ell$) is untangled.

- If $\ell = 2u$ ($u \ge 1$), then the $u$ walks $U_r = W_{2r-1} \cdot T_{2r-1}$ ($r \in [u]$) form an untangled walkage (threaded by $\widehat{T}_r = W_{2r} \cdot T_{2r}$ for $r \in [u - 1]$), with $\st(U_r) = \st(W_{2r-1})$, $\en(U_r) = \st(W_{2r})$, and $\en(W_{2r-1}) \in V(U_r)$.

**Proof.** 
For~(1), because $\cW$ and $\cT$ are walkages, any vertex shared by $\cW(a_i, b_i)$ and $\cW(a_j, b_j)$ ($i \neq j$) lies in $V(W_r) \cap V(T_s)$ with $a_i \le r \le b_i$, $a_j \le s \le b_j - 1$, and $r \notin \{s, s + 1\}$, contradicting untangledness; when $b_j + 1 = a_{j+1}$, each $T_{b_j}$ meets $\cW$ only in $W_{b_j}$ and $W_{a_{j+1}}$. For~(2), stitching $\tilde{T}_r = T_{b_r} \cdot W_{b_r+1} \cdots W_{b_{r+1}-1} \cdot T_{b_{r+1}-1}$ ($r \in [m - 1]$) uses disjoint index intervals of $\cW$ and $\cT$, inheriting untangledness. For~(3), untangledness ensures that for $1 \le r < r' \le u$, $T_{2r-1}$ meets $\cW$ only in $W_{2r-1}, W_{2r}$ (disjoint from $W_{2r'-1}$) while $T_{2r'-1}$ meets $\cW$ only in $W_{2r'-1}, W_{2r'}$ (disjoint from $W_{2r-1}$), so $\{U_r\}_{r=1}^u$ is a walkage; the same index separation shows that $\{\widehat{T}_r\}_{r=1}^{u-1}$ is an untangled threading of $\{U_r\}_{r=1}^u$, and the endpoint identities are immediate.

Instead of splitting a threaded walkage quadratically, greedy earliest-right-endpoint selection decomposes it linearly into closed walks of congestion~$2$ and untangled gaps whose sizes sum to $m - \ell$.

**Lemma.** 
Let $(\cW, \cT)$ be a threaded walkage of size $m \ge 1$. Then there exist an integer $\ell \ge 0$, a family of $\ell$ closed directed walks in $G$ of vertex congestion at most~$2$ each containing a distinct walk of $\cW$, and $\ell + 1$ (possibly empty) untangled subwalkages of $\cW$ whose sizes sum to $m - \ell$. In particular, if every untangled subwalkage of $\cW$ has size at most $u - 1$ ($u \ge 1$), then $m \le \max(\ell, 1)(2u - 1)$.

**Proof.** 
Write $\cW = \{W_1, \dots, W_m\}$, and call $\cW(i, j)$ ($1 \le i < j \le m$) *useful* if it contains a closed subwalk containing some $W_r$ ($i \le r \le j$) entirely. If an interval $[a, b] \subseteq [m]$ contains no useful $\cW(i', j')$ ($a \le i' < j' \le b$), then $\{W_a, \dots, W_b\}$ is untangled with threads $\{T_a, \dots, T_{b-1}\}$: any $v \in V(T_c) \cap V(W_r)$ with $a \le c < b$ and $r \in [a, b] \setminus \{c, c+1\}$ yields a closed subwalk from $v$ to $v$ inside $\cW(r, c+1)$ containing $W_{r+1}$ (if $r < c$) or inside $\cW(c, r)$ containing $W_{c+1}$ (if $r > c + 1$).

Greedily select useful walks $I_1 = \cW(i_1, j_1), \dots, I_\ell = \cW(i_\ell, j_\ell)$ by choosing $I_1$ minimizing $j_1$, and iteratively choosing $I_{r+1}$ with $i_{r+1} > j_r$ minimizing $j_{r+1}$ until none remain. Because $[i_1, j_1], \dots, [i_\ell, j_\ell]$ are pairwise disjoint, no member of $\cW \cup \cT$ appears in two $I_r$'s, so the $\ell$ witnessing closed subwalks have congestion at most~$2$ and contain distinct walks of $\cW$. Setting $j_0 = 0$ and $j_{\ell+1} = m + 1$, minimality of each $j_{r+1}$ ensures none of the $\ell + 1$ intervals $[j_r + 1, j_{r+1} - 1]$ ($0 \le r \le \ell$) contains a useful walk, yielding $\ell + 1$ untangled subwalkages whose sizes sum to $\sum_{r=0}^\ell (j_{r+1} - j_r - 1) = m - \ell$. If each has size at most $u - 1$, then $m - \ell \le (\ell + 1)(u - 1)$, giving $m \le u - 1 \le 2u - 1$ for $\ell = 0$ and $m \le \ell u + u - 1 \le \ell(2u - 1)$ for $\ell \ge 1$.

From any large $c$-cyclic walkage, degeneracy immediately separates a strong bramble from a clean cyclic subwalkage.

**Lemma.** 
Set $w_C(t, s) = s \, d_K(t)$. If $\cW$ is a $c$-cyclic walkage of size $w \ge w_C(t, s)$ meeting $A$, then $G$ contains either a strong bramble of size $t$ and congestion at most $c$ whose bags all meet $A$, or a cyclic subwalkage of $\cW$ of size $s$ witnessed by a sub-collection of the original closed walks.

**Proof.** 
Let $\cZ$ be the $w$ witnessing closed walks of congestion at most $c$ (each meeting $A$). If $\degen(I(\cZ)) \ge d_K(t)$, Lemma~(lem:dense-bramble) gives the strong bramble; otherwise $(d_K(t) - 1)$-degeneracy of $I(\cZ)$ yields an independent set of size at least $w / d_K(t) \ge s$ by greedy minimum-degree deletion, giving our cyclic subwalkage.

Next is the bowtie lemma: when an untangled walkage and a structured walkage intersect with high degeneracy, Proposition~(prop:mmprs) slices them into disjoint dense segment pairs, each closing a walk that traverses a full walk from both families.

**Lemma.** 
Set $d_B(t, s) = d_P(w_C(t, s), 4) = 2048 s \, d_K(t)$. Let $\cW$ be an untangled walkage meeting $A$ and $\cS$ be a structured walkage in $G$. If $\degen(I(\cW \sqcup \cS)) \ge d_B(t, s)$, then $G$ contains either a strong bramble of size $t$ and congestion at most~$2$ whose bags all meet $A$, or cyclic subwalkages of $\cW$ and $\cS$ of size $s$, witnessed by a closed walkage of size $s$ in which each closed walk contains a distinct walk of $\cW$ and a distinct walk of $\cS$.

**Proof.** 
Set $q = w_C(t, s)$ and pick a non-empty subgraph $H$ of the bipartite graph $I(\cW \sqcup \cS)$ with $\delta(H) \ge d_B(t, s) = d_P(q, 4)$. Order $\cW$ along its untangled concatenation $W$, and order $\cS$ along its untangled concatenation $S$ (if $\cS$ is untangled) or arbitrarily (if $\cS$ is cyclic). Proposition~(prop:mmprs) with $r = 4$ gives pairwise disjoint contiguous segments $X_1, \dots, X_q$ of $\cW \cap V(H)$ and $Y_1, \dots, Y_q$ of $\cS \cap V(H)$ such that each $H[X_i \cup Y_i]$ has average degree at least~$4$; iteratively pruning vertices of degree at most~$2$ leaves a non-empty subgraph $H_i \subseteq H[X_i \cup Y_i]$ with $\delta(H_i) \ge 3$. Notice that the convex-hull index intervals of $X_1, \dots, X_q$ along $\cW$ are pairwise disjoint, and likewise for $Y_1, \dots, Y_q$ along $\cS$ when $\cS$ is untangled.

We form $q$ closed walks $\cZ = \{C_1, \dots, C_q\}$ of congestion at most~$2$, each containing a walk of $X_i \subseteq \cW$ (hence meeting $A$) and a walk of $Y_i \subseteq \cS$. If $\cS$ is untangled, let $S_3^i$ be the last walk of $Y_i \cap V(H_i)$ along $S$. Since $\delta(H_i) \ge 3$, $S_3^i$ has three neighbors $W_1^i < W_2^i < W_3^i$ in $X_i \cap V(H_i)$, and $W_3^i$ has two neighbors $S_1^i < S_2^i$ in $Y_i \cap V(H_i)$ strictly preceding $S_3^i$. Picking $u_i \in V(W_1^i) \cap V(S_3^i)$ and $v_i \in V(W_3^i) \cap V(S_1^i)$, let $C_W^i$ be the subwalk of $W$ from $u_i$ to $v_i$ (containing $W_2^i$) and $C_S^i$ be the subwalk of $S$ from $v_i$ to $u_i$ (containing $S_2^i$). By Lemma~(lem:untangled-ops)(1), $\{C_W^i\}_{i=1}^q$ and $\{C_S^i\}_{i=1}^q$ are walkages, so $C_i = C_W^i \cdot C_S^i$ has congestion at most~$2$.

If $\cS$ is cyclic, witnessed by a closed walkage $\{Z(S') : S' \in \cS\}$, pick any $S^i \in Y_i \cap V(H_i)$, three neighbors $W_1^i < W_2^i < W_3^i$ of $S^i$ in $X_i \cap V(H_i)$, $u_i \in V(W_1^i) \cap V(S^i)$, and $v_i \in V(W_3^i) \cap V(S^i)$. Let $C_W^i$ be the subwalk of $W$ from $u_i$ to $v_i$ (containing $W_2^i$), and let $R_i$ start at $v_i$ on $Z(S^i)$, traverse $Z(S^i)$ twice back to $v_i$, and continue to $u_i$, so $R_i$ contains $S^i$ as a contiguous subwalk with $V(R_i) = V(Z(S^i))$. Since $\{C_W^i\}_{i=1}^q$ is a walkage and $\{V(R_i)\}_{i=1}^q$ are pairwise disjoint, $C_i = C_W^i \cdot R_i$ again has congestion at most~$2$.

Applying Lemma~(lem:declutter) to the $2$-cyclic subwalkage of $\cW$ witnessed by $\cZ$ completes the proof.

Combining Lemma~(lem:untangle) with a return linkage across its full cycle decomposition structures any well-linked walkage with only a linear factor in $u$.

**Lemma.** 
For integers $t, s, u \ge 1$, define $w_S(t, s, u) = (w_C(t, s) - 1)(2u - 1) + 1$. If $\cW$ is a walkage of size $w \ge w_S(t, s, u)$ meeting $A$ such that $\st(\cW) \cup \en(\cW)$ is well-linked, then $G$ contains either a strong bramble of size $t$ and congestion at most~$2$ whose bags all meet $A$, a cyclic subwalkage of $\cW$ of size $s$, or an untangled subwalkage of $\cW$ of size $u$.

**Proof.** 
Set $s_0 = w_C(t, s)$ and fix a linkage $\cT$ of size $w$ from $\en(\cW)$ to $\st(\cW)$. The auxiliary $1$-regular directed bipartite graph on $(\{1\} \times \st(\cW)) \sqcup (\{2\} \times \en(\cW))$ with arcs $(1, \st(W)) \to (2, \en(W))$ ($W \in \cW$) and $(2, \st(T)) \to (1, \en(T))$ ($T \in \cT$) decomposes into vertex-disjoint directed cycles $K_1, \dots, K_q$, where $K_r$ alternates $m_r \ge 1$ walks of $\cW$ and $m_r$ walks of $\cT$ ($\sum_{r=1}^q m_r = w$).

Deleting one walk of $\cT$ from each $K_r$ yields a threaded walkage of size $m_r$. Applying Lemma~(lem:untangle) to each $K_r$, either some $K_r$ contains an untangled subwalkage of size at least $u$, or each $K_r$ satisfies $m_r \le \max(\ell_r, 1)(2u - 1)$ and furnishes $c_r = \max(\ell_r, 1)$ closed walks of congestion at most~$2$ containing distinct walks of $\cW \cap K_r$ (using the $\ell_r$ closed walks of Lemma~(lem:untangle) when $\ell_r \ge 1$, or the closed concatenation of all $2 m_r$ walks of $K_r$ when $\ell_r = 0$). Because $K_1, \dots, K_q$ partition $\cW$ and $\cT$, uniting these closed walks gives a $2$-cyclic subwalkage of $\cW$ of size
\[
\sum_{r=1}^q c_r \ge \left\lceil \frac{1}{2u - 1} \sum_{r=1}^q m_r \right\rceil = \left\lceil \frac{w}{2u - 1} \right\rceil \ge s_0 = w_C(t, s),
\]
and Lemma~(lem:declutter) finishes the proof.

### Finite-averaging cyclic walkages and the ear-bramble theorem

To close an untangled walkage into a closed walkage, each walk $W_i$ sends a return linkage $\cQ_i$ from its tail back to its head. Rather than filtering cross-intersections through an auxiliary conflict graph, we pick a uniform random subset $S$ of size $4w - 2$ among $2K_0 + 1$ walks: the expected cross-traffic of each $\cQ'_i$ into $\{W_j : j \in S \setminus \{i\}\}$ falls below half its size, so Markov's inequality immediately leaves $2w - 1$ mutually clean walks.

**Lemma.** 
For integers $t \ge 2$, $\ell \ge 0$, and $w \ge 2$, set
\begin{align*}
s &= \ell_T(d_K(t), w), &
u &= \ell_T(d_B(t, s), w), &
D_0 &= d_B(t, w), \\
K_0 &= 2(4w - 3)(D_0 - 1), &
s' &= 2s + 2K_0, &
u' &= 2u + 2K_0,
\end{align*}
and define $\ell_*(t, \ell, w) = \ell + 2 w_S(t, s', u')$ and $w_*(t, w) = 2 K_0 + 1 = 4(4w - 3)(D_0 - 1) + 1$. Let $\cW = \{W_1, \dots, W_{w'}\}$ be an untangled walkage of size $w' \ge w_*(t, w)$ in which each $W_i$ carries an ordered sequence $A_i = (a_{i,1}, \dots, a_{i,\ell'})$ of $\ell' \ge \ell_*(t, \ell, w)$ distinct vertices in $V(W_i) \cap A$ at strictly increasing positions $\tau_i(a_{i,1}) < \dots < \tau_i(a_{i,\ell'})$ along $W_i$, with $A_{\cW} = \bigcup_{i=1}^{w'} A_i$ well-linked. Then $G$ contains either a strong bramble of size $t$ and congestion at most~$2$ whose bags all meet $A$, or a closed walkage $\cW'' = \{W''_1, \dots, W''_w\}$ of size $w$ such that each $W''_r$ contains a block of $\ell$ vertices from some $A_{j_r}$ (with distinct $j_1, \dots, j_w \in [w']$) whose union is well-linked.

**Proof.** 
Trimming $\cW$ to its first $w_*(t, w)$ walks (still untangled by Lemma~(lem:untangled-ops)(2)), assume $w' = 2K_0 + 1$. Set $m = w_S(t, s', u')$. For each $i \in [w']$, split $A_i$ into the disjoint blocks $A_i^- = \{a_{i,1}, \dots, a_{i,m}\}$, $A_i^0 = \{a_{i,m+1}, \dots, a_{i,m+\ell}\}$, and $A_i^+ = \{a_{i,\ell'-m+1}, \dots, a_{i,\ell'}\}$, and fix a linkage $\cQ_i$ of size $m$ from $A_i^+$ to $A_i^-$.

Applying Lemma~(lem:structure) to each $\cQ_i$, either we obtain our strong bramble immediately, or each $\cQ_i$ contains a structured subwalkage $\cQ'_i$ that is cyclic of size $q_i = s'$ or untangled of size $q_i = u'$ (trimming via Lemma~(lem:untangled-ops)(2)). If $\degen(I(\cW \sqcup \cQ'_i)) \ge D_0 = d_B(t, w)$ for some $i \in [w']$, Lemma~(lem:bowtie) yields either the strong bramble or a closed walkage of size $w$ whose walks each contain a distinct full walk $W_{j_r} \in \cW$ (and hence $A_{j_r}^0$), finishing the proof.

Otherwise $\degen(I(\cW \sqcup \cQ'_i)) \le D_0 - 1$ for every $i \in [w']$, so the bipartite graph $H_i = I((\cW \setminus \{W_i\}) \sqcup \cQ'_i)$ on $2K_0 + q_i > D_0 - 1$ vertices satisfies $|E(H_i)| < (D_0 - 1)(2K_0 + q_i)$. Let $e_{i \to j}$ count the walks in $\cQ'_i$ meeting $W_j$ ($j \neq i$), so $\sum_{j \neq i} e_{i \to j} = |E(H_i)|$. Choose a uniform random subset $S \subseteq [w']$ of size $M_S = 4w - 2$ ($6 \le M_S < 2K_0 + 1 = w'$ as $w \ge 2$ and $D_0 \ge 8192$). Conditioned on $i \in S$, each $j \neq i$ falls in $S$ with probability $(M_S - 1)/(w' - 1) = 1 / (4(D_0 - 1))$, giving
\[
\mathbb{E}\!\left[\sum_{j \in S \setminus \{i\}} e_{i \to j} \;\middle|\; i \in S\right] = \frac{|E(H_i)|}{4(D_0 - 1)} < \frac{K_0}{2} + \frac{q_i}{4}.
\]
Call $i \in S$ *good in $S$* if $\sum_{j \in S \setminus \{i\}} e_{i \to j} < K_0 + q_i/2$. By Markov's inequality, $\Pr[i \text{ is good in } S \mid i \in S] > 1/2$, so the expected number of good indices in $S$ exceeds $M_S / 2 = 2w - 1$. Fix $S$ with at least $2w - 1$ good indices $j_1 < \dots < j_{2w-1}$, and write $W'_a = W_{j_a}$ ($a \in [2w - 1]$). Because $K_0 + q_{j_a}/2$ is an integer, $\sum_{b \neq a} e_{j_a \to j_b} \le K_0 + q_{j_a}/2 - 1$; deleting from $\cQ'_{j_a}$ all walks intersecting $\bigcup_{b \neq a} V(W'_b)$ leaves a subwalkage $\cQ''_a \subseteq \cQ'_{j_a}$ disjoint from $\bigcup_{b \neq a} V(W'_b)$, of size at least $s + 1$ (if cyclic) or at least $u + 1$ (if untangled, by Lemma~(lem:untangled-ops)(2)).

Partition $[2w - 1] = Z_c \sqcup Z_u$, placing $a \in Z_c$ whenever $\cQ''_a$ contains a cyclic subwalkage $\cQ^*_a$ of size $s$. By Lemma~(lem:bowtie), any distinct $a, b \in Z_u$ with $\degen(I(\cQ''_a \sqcup \cQ''_b)) \ge d_B(t, s)$ yield our strong bramble (as $a \notin Z_c$). Pick $Z$ of size $w$ inside whichever of $Z_c, Z_u$ has size at least~$w$.

If $Z \subseteq Z_c$, let $\cZ_a$ be the closed walkage of size $s$ witnessing $\cQ^*_a$. Since $\cZ_a$ and $\cZ_b$ are walkages, any walk shared by $\cZ_a$ and $\cZ_b$ ($a \neq b$) forms an isolated edge of degree $1 < 2 \le d_K(t)$ in $I(\cZ_a \sqcup \cZ_b)$; thus if $\degen(I(\cQ^*_a \sqcup \cQ^*_b)) \ge d_K(t)$ for some distinct $a, b \in Z$, then $\degen(I(\cZ_a \cup \cZ_b)) \ge d_K(t)$ and Lemma~(lem:dense-bramble) produces our strong bramble. Otherwise Proposition~(prop:reed-wood) on $I(\bigsqcup_{a \in Z} \cQ^*_a)$ selects pairwise vertex-disjoint walks $\{Q_a \in \cQ^*_a : a \in Z\}$. If instead $Z \subseteq Z_u$, then $\degen(I(\cQ''_a \sqcup \cQ''_b)) < d_B(t, s)$ for all distinct $a, b \in Z$, so Proposition~(prop:reed-wood) on $I(\bigsqcup_{a \in Z} \cQ''_a)$ again selects pairwise vertex-disjoint walks $\{Q_a \in \cQ''_a : a \in Z\}$.

Concatenating each $Q_a$ ($a \in Z$) with the forward subwalk of $W'_a$ from $\tau_{j_a}(\en(Q_a))$ to $\tau_{j_a}(\st(Q_a))$ (which contains $A_{j_a}^0$) gives the required closed walkage $\{W''_a : a \in Z\}$.

We now reach our main structural collapse in Section~(sec:step3). Starting from $N(w) = 2 d_K(w) + 1$ closed walks, we link every pair $(W_i, W_j)$ ($i < j$). Each pair becomes either a cyclic walkage or an untangled ear-walkage (by Lemma~(lem:untangled-ops)(3)) whose walks start and end in $W_i$ while touching $W_j$. Whichever type claims at least half of the $\binom{N(w)}{2}$ pairs already induces a graph on $[N(w)]$ of average degree at least $d_K(w)$, yielding a $K_w$-minor whose branch sets form a congestion-$2$ strong bramble directly without strong systems or nested recursion.

**Lemma.** 
For $w \ge 2$, define
\begin{align*}
N(w) &= 2 d_K(w) + 1, &
M(w) &= \binom{N(w)}{2} = N(w) \, d_K(w), \\
s_B(w) &= \ell_T\!\big(d_K(w),\; M(w)\big), &
D_B(w) &= d_B\!\big(w,\; s_B(w)\big), \\
u_B(w) &= \ell_T\!\big(D_B(w),\; M(w)\big), &
\ell_E(w) &= 2 d_K(w) \cdot w_S\!\big(w,\; s_B(w),\; 2 u_B(w)\big).
\end{align*}
If $G$ contains a closed walkage $\cW = \{W_1, \dots, W_{N(w)}\}$ that is $\ell_E(w)$-linked inside $A$, then $G$ contains a strong bramble $\cB_0$ of size $w$ and vertex congestion at most~$2$ such that $V(B) \cap A \neq \emptyset$ for every $B \in \cB_0$.

**Proof.** 
Abbreviate $N = N(w)$, $M = M(w) = N d_K(w)$, $s = s_B(w)$, $D = D_B(w)$, $u = u_B(w)$, and $\ell' = w_S(w, s, 2u)$, so $\ell_E(w) = (N - 1)\ell'$. For each $i \in [N]$, pick $A_i \subseteq V(W_i) \cap A$ of size $(N - 1)\ell'$ with $\bigcup_{i=1}^N A_i$ well-linked, and partition $A_i = \bigsqcup_{j \in [N] \setminus \{i\}} A_{i,j}$ into $N - 1$ subsets of size $\ell'$.

Set $E_0 = \{(i, j) : 1 \le i < j \le N\}$ ($|E_0| = M$). For each $e = (i, j) \in E_0$, fix a linkage $\cL_e$ of size $\ell'$ from $A_{i,j}$ to $A_{j,i}$ and apply Lemma~(lem:structure) with parameters $(w, s, 2u)$. Either $\cB_0$ is returned immediately; or $\cL_e$ contains a cyclic subwalkage of size $s$, witnessed by a closed walkage $\cE_e$ of size $s$ whose walks meet $A$, $V(W_i)$, and $V(W_j)$; or $\cL_e$ contains an untangled subwalkage of size $2u$, from which Lemma~(lem:untangled-ops)(3) extracts an untangled walkage $\cU_e$ of size $u$ in which every $U \in \cU_e$ satisfies $\st(U), \en(U) \in A_{i,j} \subseteq V(W_i) \cap A$ and $V(U) \cap A_{j,i} \neq \emptyset$ (hence $V(U) \cap V(W_j) \neq \emptyset$). Partition $E_0 = E_c \sqcup E_u$ accordingly.

While there exist distinct $e, e' \in E_u$ with $\degen(I(\cU_e \sqcup \cU_{e'})) \ge D = d_B(w, s)$, apply Lemma~(lem:bowtie) to $\cU_e$ and $\cU_{e'}$: either we obtain $\cB_0$ immediately, or we obtain closed walkages $\cE_e$ and $\cE_{e'}$ of size $s$ whose members contain walks of $\cU_e$ and $\cU_{e'}$ respectively (hence still meet $A$ and both endpoint walks), and we move $e, e'$ from $E_u$ to $E_c$. This terminates in at most $M/2$ steps.

At termination, $|E_c| + |E_u| = M = N d_K(w)$, so one of the two sets---call it $E_*$---satisfies $\frac{1}{2} N d_K(w) \le |E_*| \le M$. If $E_* = E_c$, check whether $\degen(I(\cE_e \sqcup \cE_{e'})) \ge d_K(w)$ for some distinct $e, e' \in E_c$; if so, discarding isolated degree-$1$ shared walks shows $\degen(I(\cE_e \cup \cE_{e'})) \ge d_K(w)$, and Lemma~(lem:dense-bramble) produces $\cB_0$. Otherwise Proposition~(prop:reed-wood) on $I(\bigsqcup_{e \in E_*} \cE_e)$ selects pairwise vertex-disjoint closed walks $\{Z_e \in \cE_e : e \in E_*\}$; rerooting each $Z_e$ ($e = (i, j)$) at a vertex of $V(Z_e) \cap V(W_i)$ gives a closed walk $Y_e$ with $\st(Y_e) = \en(Y_e) \in V(W_i)$ and $V(Y_e) \cap V(W_j) \neq \emptyset$. If instead $E_* = E_u$, then $\degen(I(\cU_e \sqcup \cU_{e'})) < D$ for all distinct $e, e' \in E_u$, so Proposition~(prop:reed-wood) on $I(\bigsqcup_{e \in E_*} \cU_e)$ selects pairwise vertex-disjoint walks $\{Y_e \in \cU_e : e \in E_*\}$, each with $\st(Y_e), \en(Y_e) \in V(W_i)$ and $V(Y_e) \cap V(W_j) \neq \emptyset$ for $e = (i, j)$.

In either case, $H_* = ([N], E_*)$ has average degree $2|E_*|/N \ge d_K(w) \ge c_0 w \sqrt{\log_2(w+1)}$, so Proposition~(prop:kostochka) gives $K_w$ as a minor: pairwise disjoint non-empty branch sets $S_1, \dots, S_w \subseteq [N]$ with each $H_*[S_r]$ connected and an edge $e_{r, r'} \in E_*$ between $S_r$ and $S_{r'}$ for every $1 \le r < r' \le w$. Put $E_1 = (\bigcup_{r=1}^w E(H_*[S_r])) \cup \{e_{r,r'} : 1 \le r < r' \le w\} \subseteq E_*$, and for each $r \in [w]$ define
\[
B_r = \left(\bigcup_{i \in S_r} W_i\right) \cup \left(\bigcup_{\substack{e = (i, j) \in E_1 \\ i \in S_r}} Y_e\right).
\]
Every $B_r$ meets $A$ (via any $W_i$ with $i \in S_r$). Because $S_1, \dots, S_w$ are pairwise disjoint, each $W_i$ lies in at most one $B_r$ and each $e = (i, j) \in E_1$ ($i < j$) has $i \in S_r$ for at most one $r \in [w]$; since $\{W_i\}_{i=1}^N$ and $\{Y_e\}_{e \in E_*}$ are walkages, $\{B_1, \dots, B_w\}$ has congestion at most~$2$.

For strong connectivity, each $W_i$ ($i \in S_r$) is strongly connected, and for every internal edge $e = (i, j) \in E(H_*[S_r])$ ($i < j$), the ear $Y_e \subseteq B_r$ starts in $V(W_i)$, visits $V(W_j)$, and ends in $V(W_i)$, mutually linking $W_i$, $W_j$, and $V(Y_e)$; connectedness of $H_*[S_r]$ makes $(\bigcup_{i \in S_r} W_i) \cup (\bigcup_{e \in E(H_*[S_r])} Y_e)$ strongly connected, and every cross-edge $e = (i, j) \in E_1$ with $i \in S_r, j \notin S_r$ attaches an ear $Y_e$ whose endpoints both lie in $V(W_i)$, preserving strong connectivity. Finally, for $1 \le r < r' \le w$, writing $e_{r,r'} = (i, j)$ ($i < j$), one of $\{B_r, B_{r'}\}$ contains $Y_{e_{r,r'}}$ and the other contains $W_j$, so $\emptyset \neq V(Y_{e_{r,r'}}) \cap V(W_j) \subseteq V(B_r) \cap V(B_{r'})$.

Composing Lemmas~(lem:cws) and~(lem:ear-bramble) along a simple directed path spine yields the $O(w^{14}(\log_2(w+2))^7)$ bound.

**Theorem.** 
For $w \ge 2$, define
\[
p(w) = w_*\!\big(w,\; N(w)\big) \cdot \ell_*\!\big(w,\; \ell_E(w),\; N(w)\big).
\]
Then $p(w) = O\!\big(w^{14} (\log_2(w + 2))^7\big)$. Whenever $G$ contains a simple directed path $P$ and a well-linked set $A \subseteq V(P)$ of size $p(w)$, $G$ contains a strong bramble $\cB_0$ of size $w$ and vertex congestion at most~$2$ such that $V(B) \cap A \neq \emptyset$ for every $B \in \cB_0$.

**Proof.** 
Order $A = (a_1, \dots, a_{p(w)})$ along $P$, put $\tilde{w} = w_*(w, N(w))$ and $\tilde{\ell} = \ell_*(w, \ell_E(w), N(w))$, partition $A$ into $\tilde{w}$ consecutive blocks of size $\tilde{\ell}$, and let $W_i$ be the subpath of $P$ from the first to the last vertex of the $i$-th block ($i \in [\tilde{w}]$). Threaded by the intervening subpaths of $P$, $\{W_1, \dots, W_{\tilde{w}}\}$ is an untangled walkage satisfying Lemma~(lem:cws) with parameters $(w, \ell_E(w), N(w))$, yielding either $\cB_0$ directly or a closed walkage of size $N(w)$ that is $\ell_E(w)$-linked inside $A$, from which Lemma~(lem:ear-bramble) produces $\cB_0$.

Writing $d = d_K(w) = \Theta(w (\log_2(w+2))^{1/2})$, Lemma~(lem:ear-bramble) gives $N(w) = \Theta(d)$, $M(w) = \Theta(d^2)$, $s_B(w) = \Theta(d^3)$, $D_B(w) = \Theta(d^4)$, $u_B(w) = \Theta(d^6)$, $w_S(w, s_B(w), 2 u_B(w)) = \Theta(s_B(w) \, d \, u_B(w)) = \Theta(d^{10})$, and $\ell_E(w) = \Theta(d^{11})$. Inside Lemma~(lem:cws) at $(w, \ell_E(w), N(w))$, we have $s = \Theta(d^2)$, $u = \Theta(d^4)$, $D_0 = \Theta(d^2)$, $K_0 = \Theta(d^3)$, $s' = \Theta(d^3)$, $u' = \Theta(d^4)$, and $w_S(w, s', u') = \Theta(d^8)$, so $\tilde{\ell} = \Theta(d^{11})$ and $\tilde{w} = \Theta(d^3)$. Hence $p(w) = \tilde{w} \tilde{\ell} = \Theta(d^{14}) = \Theta(w^{14}(\log_2(w+2))^7)$.

## Extracting a Bipartite Sub-Bramble Linked to $T$

If a strong bramble of size $78k$ and congestion~$2$ fails to yield $k$ half-integral odd cycles via disjoint odd triples of bags, then the remaining $72k$ bags must agree in parity globally: their union is bipartite while retaining enough vertices of $A$ to stay tethered to the unique giant non-bipartite component after any deletion of fewer than $18k$ vertices.

**Lemma.** 
Let $k \ge 2$, and suppose $G$ satisfies $(\star_k)$ with $s(k) \ge 2 p(78k)^2$. Let $(P, A)$ be the spine from Lemma~(lem:spine) for $p = p(78k)$, and let $\cB_0$ be the congestion-$2$ strong bramble of size $78k$ from Theorem~(thm:spine-to-bramble) (with $V(B) \cap A \neq \emptyset$ for all $B \in \cB_0$). Then either $\nu_2(G) \ge k$, or there exists $\cB \subseteq \cB_0$ of size $|\cB| = 72k$ such that the subgraph union $U = \bigcup_{B \in \cB} B$ (with $V(U) = \bigcup_{B \in \cB} V(B)$ and $E(U) = \bigcup_{B \in \cB} E(B)$, not necessarily induced in $G$) is bipartite, and $\cB$ obeys property $(\dagger_{18k})$: for every $Y \subseteq V(G)$ with $|Y| < 18k$, every bag $B \in \cB$ disjoint from $Y$ lies inside the unique non-bipartite strong component $C_Y$ of $G - Y$.

**Proof.** 
Greedily extract pairwise disjoint triples $\{B_{a_i}, B_{b_i}, B_{c_i}\} \subseteq \cB_0$ whose subgraph union contains a simple directed odd cycle $O_i$, until none remain. If at least $2k - 1$ triples are extracted, then $O_1, \dots, O_{2k-1}$ inherit congestion at most~$2$ from $\cB_0$, and Remark~(rem:conventions) gives $\nu_2(G) \ge \lceil (2k - 1)/2 \rceil = k$.

Otherwise at most $2k - 2$ triples ($6k - 6$ bags) are removed, leaving at least $72k + 6$ bags; pick $\cB$ of size $72k$ among them, so no triple in $\cB$ has a directed odd cycle in its union. Fix $B_0 \in \cB$ and a proper $2$-coloring $c_0 \colon V(B_0) \to \{0, 1\}$. For every $B \in \cB$, $B_0 \cup B$ is strongly connected and odd-cycle-free, so it has a unique proper $2$-coloring $c_B$ extending $c_0$. For any $B, B' \in \cB$, $B_0 \cup B \cup B'$ is likewise strongly connected and odd-cycle-free, so its unique proper $2$-coloring extending $c_0$ agrees with both $c_B$ and $c_{B'}$. Hence $c_B$ and $c_{B'}$ agree on $V(B) \cap V(B')$, gluing into a proper $2$-coloring $c \colon V(U) \to \{0, 1\}$ of $U$.

To check $(\dagger_{18k})$, fix $Y \subseteq V(G)$ with $|Y| \le 18k - 1 < s(k)$, and set $\cB_Y = \{B \in \cB : V(B) \cap Y = \emptyset\}$ and $U_Y = \bigcup_{B \in \cB_Y} B$. Since $\cB$ has congestion at most~$2$, $|\cB_Y| \ge 72k - 2|Y| \ge 36k + 2$, so $U_Y$ is strongly connected in $G - Y$ and $|A \cap V(U_Y)| \ge \lceil |\cB_Y|/2 \rceil \ge 18k + 1 > |Y|$. By $(\star_k)$, $Z = T \cap V(C_Y)$ has $|Z| > |T|/2$. Restricting the order-$p$ linkages between $A$ and $Z$ from Lemma~(lem:spine) to $A \cap V(U_Y)$ produces more than $|Y|$ pairwise vertex-disjoint paths in each direction between $V(U_Y)$ and $V(C_Y)$ in $G$, so at least one path in each direction avoids $Y$. Strong connectivity of $U_Y$ and maximality of $C_Y$ in $G - Y$ force $U_Y \subseteq C_Y$.

## Two-Phase Menger and Directional Arc Pruning in $G \times \Ktwo$

We now close the proof inside $D = G \times \Ktwo$. A single Menger call between the two lifts $U^+$ and $U^-$ can suffer congestion~$3$: a lifted path might visit $v$ on both layers while a closing walk in $U$ uses $v$ a third time. Our two-phase argument blocks this collision: Phase~1 extracts $18k$ disjoint odd-lift bridges $\cP$; bramble-minimal shortening clears their interiors from the $36k$ remaining bags $\cB_r$; two directional arc-pruning rules sever arcs entering unshielded vertices of $\cB_r^+$ or leaving unshielded vertices of $\cB_r^-$ while keeping every Phase~1 bridge intact; and Phase~2 Menger extracts $6k$ paths whose $2k$ endpoint-disjoint closures in $U$ have exact congestion at most~$2$ (Figure~(fig:two-phase)).

\begin{figure}[t]
\centering
\begin{tikzpicture}[
  >=Stealth,
  font=\small,
  bag/.style={draw, rounded corners=3pt, minimum width=1.8cm, minimum height=0.72cm, align=center},
  p1/.style={->, thick, blue!70!black},
  p2/.style={->, very thick, red!75!black},
  pruned/.style={->, dashed, gray!70!black}
]
  \node[bag, fill=blue!8] (sp) at (0, 2.6) {$\cB_s^+$};
  \node[bag, fill=orange!12] (rp) at (4.8, 2.6) {$R^+ = \cB_r^+$};
  \node[bag, fill=gray!8] (ep) at (9.6, 2.6) {$\cB_e^+$};
  \node[left=0.35cm of sp, font=\footnotesize\bfseries] {$U^+$};

  \node[bag, fill=gray!8] (sm) at (0, 0) {$\cB_s^-$};
  \node[bag, fill=orange!12] (rm) at (4.8, 0) {$R^- = \cB_r^-$};
  \node[bag, fill=blue!8] (em) at (9.6, 0) {$\cB_e^-$};
  \node[left=0.35cm of sm, font=\footnotesize\bfseries] {$U^-$};

  \draw[p1] (sp.south east) .. controls (2.2, 1.55) and (7.4, 1.05) .. (em.north west);
  \node[text=blue!70!black, fill=white, inner sep=2pt, font=\footnotesize] at (2.15, 1.65) {Phase~1: $\cP$ (avoids $R^+\!\cup\!R^-$)};

  \draw[p2] (rp.south) -- (rm.north)
    node[pos=0.45, right=4pt, fill=white, inner sep=2pt, font=\footnotesize, text=red!75!black] {Phase~2: $Q_i$ in $D'$};

  \draw[pruned] (2.9, 3.25) -- (rp.north west)
    node[pos=0.0, above, font=\scriptsize] {Rule 1: cut arcs into $R^+ \setminus S^+$};
  \draw[pruned] (rm.south east) -- (6.7, -0.65)
    node[pos=1.0, below, font=\scriptsize] {Rule 2: cut arcs out of $R^- \setminus E^-$};
\end{tikzpicture}
\caption{Two-phase Menger and directional arc pruning in $D = G \times \Ktwo$. After $\cB$-minimal shortening, the $18k$ Phase~1 bridges $\cP$ and the lifts $\cB_s^+$, $\cB_e^-$ survive Rules~1 and~2 in $D'$, certifying a Phase~2 linkage $\cQ$ of $6k$ paths from $R^+$ to $R^-$ whose closures in $U$ have congestion at most~$2$.}
\end{figure}

**Theorem.** 
Let $k \ge 1$ be an integer. Suppose $G$ contains a strong bramble $\cB$ of size $72k$ and vertex congestion at most~$2$ such that $U = \bigcup_{B \in \cB} B$ admits a proper $2$-coloring $c \colon V(U) \to \{0, 1\}$ and $\cB$ satisfies $(\dagger_{18k})$: for every $Y \subseteq V(G)$ with $|Y| < 18k$, all bags of $\cB$ disjoint from $Y$ lie in a single non-bipartite strong component of $G - Y$. Then $G$ contains $2k$ closed directed odd walks of vertex congestion at most~$2$, and hence $\nu_2(G) \ge k$.

**Proof.** 
In $D = G \times \Ktwo$ ($\pi(v, i) = v$), set $B^+ = \{(v, c(v)) : v \in V(B)\}$ and $B^- = \{(v, 1 - c(v)) : v \in V(B)\}$ for each $B \in \cB$, and put $U^+ = \bigcup_{B \in \cB} B^+$ and $U^- = \bigcup_{B \in \cB} B^-$. Then $U^+ \cap U^- = \emptyset$, every $D[B^+]$ and $D[B^-]$ is strongly connected (arcs of $B \subseteq U$ flip $c$), and any $v \in V(B_1) \cap V(B_2)$ gives $(v, c(v)) \in B_1^+ \cap B_2^+$ and $(v, 1 - c(v)) \in B_1^- \cap B_2^-$.

For a spanning subgraph $H \subseteq D$ and $\cX, \cY \subseteq \cB$, let $\cM(H; \cX^+, \cY^-)$ be obtained from $H$ by adjoining a source $a_B$ with arcs to $B^+$ ($B \in \cX$) and a sink $b_B$ with arcs from $B^-$ ($B \in \cY$); write $S_{\cX} = \{a_B : B \in \cX\}$ and $T_{\cY} = \{b_B : B \in \cY\}$.

Split $\cB = \cB_A \sqcup \cB_B$ with $|\cB_A| = |\cB_B| = 36k$. If $W = \{a_B : B \in \cB_1\} \cup \{b_B : B \in \cB_2\} \cup X$ ($\cB_1 \subseteq \cB_A$, $\cB_2 \subseteq \cB_B$, $X \subseteq V(D)$) separated $S_{\cB_A}$ from $T_{\cB_B}$ in $\cM(D; \cB_A^+, \cB_B^-)$ with $|\cB_1| + |\cB_2| + |X| \le 18k - 1$, then $Y = \pi(X)$ has $|Y| \le 18k - 1$ and meets at most $2|X|$ bags of $\cB$. Since $|\cB_1| + 2|X| \le 36k - 2 < 36k$ and symmetrically $|\cB_2| + 2|X| < 36k$, there exist $B_a \in \cB_A \setminus \cB_1$ and $B_b \in \cB_B \setminus \cB_2$ avoiding $Y$. By $(\dagger_{18k})$, $B_a$ and $B_b$ lie in a single non-bipartite strong component $C_Y$ of $G - Y$, so $C_Y \times \Ktwo \subseteq D - X$ is strongly connected and joins $B_a^+$ to $B_b^-$ outside $W$, a contradiction. By Menger's theorem, stripping auxiliary terminals gives $18k$ pairwise vertex-disjoint paths $\cP = \{P_1, \dots, P_{18k}\}$ in $D$ and injective maps $h^+ \colon \cP \to \cB_A$, $h^- \colon \cP \to \cB_B$ with $\st(P) \in h^+(P)^+$ and $\en(P) \in h^-(P)^-$ (all of length at least~$1$ since $U^+ \cap U^- = \emptyset$).

Maintain vertex-disjoint $\cP$ ($|\cP| = 18k$) and injective $h^+, h^- \colon \cP \to \cB$ with disjoint images $\cB_s = h^+(\cP)$ and $\cB_e = h^-(\cP)$, setting $\cB_r = \cB \setminus (\cB_s \cup \cB_e)$ ($|\cB_r| = 36k$). Whenever some $P \in \cP$ has an internal vertex $x \in V(P) \setminus \{\st(P), \en(P)\}$ in $B^+$ (respectively $B^-$) for some $B \in \cB_r$, replace $P$ by its suffix $P[x \to \en(P)]$ and set $h^+(P) \leftarrow B$ (respectively its prefix $P[\st(P) \to x]$ and $h^-(P) \leftarrow B$). Each step preserves all invariants while strictly decreasing $\sum_{P \in \cP} |E(P)|$, terminating with no internal vertex of any $P \in \cP$ in $\bigcup_{B \in \cB_r} (B^+ \cup B^-)$ ($\cB$-minimality).

Put $S^+ = \bigcup_{B \in \cB_s} B^+$, $E^- = \bigcup_{B \in \cB_e} B^-$, $R^+ = \bigcup_{B \in \cB_r} B^+$, and $R^- = \bigcup_{B \in \cB_r} B^-$. Form the spanning subgraph $D' \subseteq D$ by deleting every arc $(u, v) \in E(D)$ with $v \in R^+ \setminus S^+$ (Rule~1) and every arc $(u, v) \in E(D)$ with $u \in R^- \setminus E^-$ (Rule~2).

Every arc of $D[B^+]$ ($B \in \cB_s$), every arc of $D[B^-]$ ($B \in \cB_e$), and every arc of every $P \in \cP$ survives in $D'$. Indeed, an arc $(u, v)$ of $D[B^+]$ ($B \in \cB_s$) has $v \in S^+$ (escaping Rule~1) and $u \in U^+$ (disjoint from $R^- \subseteq U^-$, escaping Rule~2); symmetrically for $D[B^-]$ ($B \in \cB_e$). For an arc $(u, v)$ of $P \in \cP$, $v \neq \st(P)$ is either internal ($v \notin R^+$ by $\cB$-minimality) or equals $\en(P) \in U^-$ (disjoint from $R^+ \subseteq U^+$), escaping Rule~1; symmetrically, $u \neq \en(P)$ escapes Rule~2.

Now suppose $W' = \{a_B : B \in \cB'_1\} \cup \{b_B : B \in \cB'_2\} \cup X'$ ($\cB'_1, \cB'_2 \subseteq \cB_r$, $X' \subseteq V(D')$) separated $S_{\cB_r}$ from $T_{\cB_r}$ in $\cM(D'; \cB_r^+, \cB_r^-)$ with $|\cB'_1| + |\cB'_2| + |X'| \le 6k - 1$. Each $x \in X'$ lies on at most one path of $\cP$ and (since $U^+ \cap U^- = \emptyset$ and $\cB$ has congestion at most~$2$) in at most two sets among $\{B^+ : B \in \cB_s\} \sqcup \{B^- : B \in \cB_e\}$, hitting $V(P) \cup h^+(P)^+ \cup h^-(P)^-$ for at most $3|X'| \le 18k - 3 < 18k$ paths $P \in \cP$; pick $P \in \cP$ with $X' \cap (V(P) \cup h^+(P)^+ \cup h^-(P)^-) = \emptyset$. Likewise $|\cB'_1| + |\cB'_2| + 2|\pi(X')| \le 12k - 2 < 36k$, so pick $B^* \in \cB_r \setminus (\cB'_1 \cup \cB'_2)$ with $V(B^*) \cap \pi(X') = \emptyset$. Picking $x_0 \in B^{*+} \cap h^+(P)^+$ and $y_0 \in h^-(P)^- \cap B^{*-}$ (both outside $X'$), the survival of $D[h^+(P)^+]$, $P$, and $D[h^-(P)^-]$ in $D'$ gives a walk $x_0 \leadsto \st(P) \leadsto \en(P) \leadsto y_0$ in $D' - X'$, a contradiction.

Menger's theorem therefore yields $6k$ pairwise vertex-disjoint paths $\cQ = \{Q_1, \dots, Q_{6k}\}$ in $D'$ and injective maps $g^+, g^- \colon \cQ \to \cB_r$ with $\st(Q) \in g^+(Q)^+$ and $\en(Q) \in g^-(Q)^-$. In the conflict graph on $\cQ$ joining distinct $Q, Q'$ whenever $\{g^+(Q), g^-(Q)\} \cap \{g^+(Q'), g^-(Q')\} \neq \emptyset$, injectivity of $g^+$ and $g^-$ bounds the maximum degree by~$2$, so greedy selection extracts $2k$ paths---relabeled $Q_1, \dots, Q_{2k}$---whose endpoint bag-sets $\{A_i, C_i\} = \{g^+(Q_i), g^-(Q_i)\}$ ($A_i = C_i$ permitted) are pairwise disjoint subsets of $\cB_r$.

For each $i \in [2k]$, write $\st(Q_i) = (u_i, c(u_i)) \in A_i^+$ and $\en(Q_i) = (v_i, 1 - c(v_i)) \in C_i^-$. Pick a directed path $Z_i^*$ in the strongly connected subgraph $C_i \cup A_i \subseteq U$ from $v_i$ to $u_i$ (length $0$ if $v_i = u_i$) and set $W_i = \pi(Q_i) \cdot Z_i^*$. Since $Q_i \colon (u_i, c(u_i)) \leadsto (v_i, 1 - c(v_i))$ in $G \times \Ktwo$ and $Z_i^* \colon v_i \leadsto u_i$ in $2$-colored $U$, we have $|\pi(Q_i)| \equiv c(u_i) + c(v_i) + 1 \pmod 2$ and $|Z_i^*| \equiv c(u_i) + c(v_i) \pmod 2$, so $|W_i|$ is odd; pick a simple directed odd cycle $O_i \subseteq W_i$.

Finally, fix $v \in V(G)$ to check congestion at most~$2$. If $v \notin V(U)$, then $v \notin V(Z_i^*)$ and only $(v, 0), (v, 1)$ can occur across the disjoint paths $Q_1, \dots, Q_{2k}$, giving congestion at most~$2$. If $v \in V(U)$, set $v^+ = (v, c(v))$ and $v^- = (v, 1 - c(v))$, and let $n_s, n_e, n_r$ count the bags containing $v$ in $\cB_s, \cB_e, \cB_r$ ($n_s + n_e + n_r \le 2$). Every $i \in [2k]$ with $v \in V(W_i)$ satisfies at least one of three conditions: (i) $v \in V(C_i \cup A_i)$ (covering $v \in V(Z_i^*)$, $v^+ = \st(Q_i)$, and $v^- = \en(Q_i)$), occurring for at most $n_r$ indices since $\{A_i, C_i\}_{i=1}^{2k}$ are pairwise disjoint in $\cB_r$; (ii) $v^+ \in V(Q_i) \setminus \{\st(Q_i)\}$ ($Q_i$ enters $v^+$ in $D'$), occurring for at most one index by disjointness of $\cQ$ and $0$ if $n_r \ge 1$ and $n_s = 0$ (as then $v^+ \in R^+ \setminus S^+$ has in-degree $0$ in $D'$ by Rule~1), hence at most $\ind{n_r = 0 \lor n_s \ge 1}$ indices; or (iii) $v^- \in V(Q_i) \setminus \{\en(Q_i)\}$, symmetrically at most $\ind{n_r = 0 \lor n_e \ge 1}$ indices by Rule~2. Across $n_s + n_e + n_r \le 2$,
\[
n_r + \ind{n_r = 0 \lor n_s \ge 1} + \ind{n_r = 0 \lor n_e \ge 1} \le 2
\]
(being at most $0+1+1$ for $n_r = 0$, $1+1$ for $n_r = 1$ since $n_s + n_e \le 1$, and $2+0+0$ for $n_r = 2$). Thus $\{O_1, \dots, O_{2k}\}$ has congestion at most~$2$, and Remark~(rem:conventions) yields $\nu_2(G) \ge \lceil 2k / 2 \rceil = k$.

**Proof (Proof of Theorem~(thm:main)).** 
By Theorem~(thm:spine-to-bramble), $2 p(78k)^2 = O(k^{28}(\log_2(k + 2))^{14})$, so we fix an absolute constant $C_0 \ge 1$ such that $2 p(78k)^2 \le s(k) := C_0 k^{28} (\log_2(k + 2))^{14}$ for all $k \ge 2$. Set $L(k) = (\log_2(k + 2))^{14}$ (non-decreasing on $\N^+$ with $L(k) > 1$), $F(1) = 0$, $F(k) = 3 C_0 k^{29} (\log_2(k + 2))^{14}$ for $k \ge 2$, and $C = 3 C_0$.

For any $k \ge 2$ and any digraph $G$ obeying $(\star_k)$, Lemma~(lem:spine) gives a spine $(P, A)$ of size $p(78k)$ linked to every majority subset of $T$; Theorem~(thm:spine-to-bramble) extracts a congestion-$2$ strong bramble $\cB_0$ of size $78k$ meeting $A$; and Lemma~(lem:bip-bramble) with Theorem~(thm:two-phase) yields $\nu_2(G) \ge k$. Lemma~(lem:superadditive) therefore gives $\nu_2(G) \ge k$ or $\tau(G) \le F(k)$ for all $G$ and $k \ge 1$.

Finally, $\ln t \le t / e$ ($t > 0$) and $k + 2 \le 3k$ ($k \ge 1$) give
\[
\ln(k + 2) = 14 \ln\!\big((k + 2)^{1/14}\big) \le \frac{14}{e}(k + 2)^{1/14} \le \frac{14}{e}(3k)^{1/14},
\]
so $(\log_2(k + 2))^{14} \le 3 \bigl(\frac{14}{e \ln 2}\bigr)^{14} k$ and $F(k) \le 3 C \bigl(\frac{14}{e \ln 2}\bigr)^{14} k^{30}$ for every $k \ge 1$.

## Verification and Acknowledgments

The language model Gemini 4 Neon did the heavy lifting on both the proof and the prose; the author claims no mastery of the subject. A computer-checked Lean proof of the main result is archived at <https://doi.org/10.5281/zenodo.25043301>. The formalization is independently verified and registered in the Palomar Registry (`PALOMAR-2026-12-18-000166`, <https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000166&version=1>).

## References

- **[CamposLNS2026]** V.~A. Campos, R.~Lopes, R.~Nogueira, and I.~Sau,
*Polynomial directed treewidth forces a large bramble with congestion two*,
preprint, arXiv:2610.13270, 2026.

- **[ChuzhoyTan2021]** J.~Chuzhoy and Z.~Tan,
*Towards tight(er) bounds for the excluded grid theorem*,
J.\ Combin.\ Theory Ser.\ B **146** (2021), 219--265.

- **[ErdosPosa1965]** P.~Erd\H{o}s and L.~P\'osa,
*On the independent circuits contained in a graph*,
Canad.\ J.\ Math.\ **17** (1965), 347--352.

- **[GorskyKKW2024]** M.~Gorsky, K.~Kawarabayashi, S.~Kreutzer, and S.~Wiederrecht,
*Packing even directed circuits quarter-integrally*,
in: Proceedings of the 56th Annual ACM Symposium on Theory of Computing (STOC 2024),
ACM, New York, 2024, pp.~692--703.

- **[KawarabayashiKreutzer2015]** K.~Kawarabayashi and S.~Kreutzer,
*The directed grid theorem*,
in: Proceedings of the 47th Annual ACM Symposium on Theory of Computing (STOC 2015),
ACM, New York, 2015, pp.~655--664; arXiv:1411.5681.

- **[KawarabayashiKKX2025]** K.~Kawarabayashi, S.~Kreutzer, O.~Kwon, and Q.~Xie,
*A half-integral Erd\H{o*s--P\'osa theorem for directed odd cycles},
J.\ Combin.\ Theory Ser.\ B **172** (2025), 115--145; arXiv:2007.12257.

- **[KawarabayashiTW2020]** K.~Kawarabayashi, R.~Thomas, and P.~Wollan,
*Quickly excluding a non-planar graph*,
preprint, arXiv:2010.12397, 2020.

- **[Kostochka1984]** A.~V. Kostochka,
*Lower bound of the Hadwiger number of graphs by their average degree*,
Combinatorica **4** (1984), no.~4, 307--316, doi:10.1007/BF02579141.

- **[MasarikMPRS2022]** T.~Masa\v{r}\'{\i}k, I.~Muzi, M.~Pilipczuk, P.~Rz\k{a}\.{z}ewski, and M.~Sorge,
*Packing directed cycles quarter- and half-integrally*,
Combinatorica **42** (2022), Suppl.~2, 1409--1438; arXiv:1907.02494.

- **[MasarikPRS2022]** T.~Masa\v{r}\'{\i}k, M.~Pilipczuk, P.~Rz\k{a}\.{z}ewski, and M.~Sorge,
*Constant congestion brambles in directed graphs*,
SIAM J.\ Discrete Math.\ **36** (2022), no.~2, 922--938; arXiv:2103.08445.

- **[Menger1927]** K.~Menger,
*Zur allgemeinen Kurventheorie*,
Fund.\ Math.\ **10** (1927), 96--115.

- **[Reed1999]** B.~Reed,
*Mangoes and blueberries*,
Combinatorica **19** (1999), no.~2, 267--296, doi:10.1007/s004930050056.

- **[ReedRST1996]** B.~Reed, N.~Robertson, P.~Seymour, and R.~Thomas,
*Packing directed circuits*,
Combinatorica **16** (1996), no.~4, 535--554, doi:10.1007/BF01271272.

- **[ReedWood2012]** B.~A. Reed and D.~R. Wood,
*Polynomial treewidth forces a large grid-like-minor*,
European J.\ Combin.\ **33** (2012), no.~3, 374--379; arXiv:0809.0724.

- **[Thomason1984]** A.~Thomason,
*An extremal function for contractions of graphs*,
Math.\ Proc.\ Cambridge Philos.\ Soc.\ **95** (1984), no.~2, 261--265, doi:10.1017/S0305004100061521.

- **[Thomassen1988]** C.~Thomassen,
*On the presence of disjoint subgraphs of a specified type*,
J.\ Graph Theory **12** (1988), no.~1, 101--111.
