# A Polynomial Half-Integral Erdős–Pósa Theorem for Directed Odd Cycles

- **Author:** Linh V. H. Le (`Unaffiliated, USA`, ORCID `0009-0009-4743-5806`)
- **Repository:** <https://github.com/linh-math-proofs/kawarabayashi-kreutzer-2007-12257-q15d342fb>
- **Source problem:** arXiv:2007.12257
- **Zenodo DOI:** <https://doi.org/10.5281/zenodo.25043301>
- **Canonical files:** [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) · [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) · [`CITATION.cff`](CITATION.cff)

---
## Abstract

We answer Question~2 of Kawarabayashi, Kreutzer, Kwon, and Xie (*J.\ Combin.\ Theory Ser.\ B* **172** (2025), 115--145; arXiv:2007.12257) affirmatively: there exists an absolute constant $C > 0$ such that every finite loopless directed graph $G$ and every positive integer $k$ admit either a half-integral packing of $k$ simple directed odd cycles with pairwise distinct vertex sets (each vertex belongs to at most two cycles), or a directed odd cycle transversal of size at most $C k^{29}(\log_2(k+2))^{14}$ (for $k \ge 2$, and $0$ for $k = 1$), hence at most $O(k^{30})$. Our proof avoids the Directed Grid Theorem completely, combining a superadditive separation reduction, a collapsed ear-walkage strong bramble theorem, and a two-phase Menger and directional arc-pruning argument in the bipartite double cover $G \times \Ktwo$.

## Introduction

Erd\H{o}s and P\'osa~\cite{ErdosPosa1965} proved that every undirected graph either contains $k$ vertex-disjoint cycles or has a feedback vertex set of size $O(k \log k)$. For undirected odd cycles, vertex-disjoint packing fails to bound the transversal number because of Escher walls (Lov\'asz and Schrijver; see~\cite{Thomassen1988}), yet Reed~\cite{Reed1999} restored duality for *half-integral* packings, where every vertex lies in at most two cycles; combining Reed's work with Chuzhoy and Tan~\cite{ChuzhoyTan2021} and Kawarabayashi, Thomas, and Wollan~\cite{KawarabayashiTW2020} yields a polynomial bound.

In directed graphs, Reed, Robertson, Seymour, and Thomas~\cite{ReedRST1996} settled Younger's conjecture for all directed cycles with a non-elementary bound; Masa\v{r}\'{\i}k, Muzi, Pilipczuk, Rz\k{a}\.{z}ewski, and Sorge~\cite{MasarikMPRS2022} proved polynomial quarter- and half-integral bounds for directed cycles; and Gorsky, Kawarabayashi, Kreutzer, and Wiederrecht~\cite{GorskyKKW2024} established a quarter-integral Erd\H{o}s--P\'osa theorem for directed even cycles. For directed odd cycles, Kawarabayashi, Kreutzer, Kwon, and Xie~\cite[Theorem~1.2]{KawarabayashiKKX2025} proved a half-integral Erd\H{o}s--P\'osa theorem whose bound $f(i) \le 96 f_{\mathrm{wall}}^2(2^{34} i^6 + 4 i f(i-1))$ inherits an exponential tower from the Directed Grid Theorem of Kawarabayashi and Kreutzer~\cite{KawarabayashiKreutzer2015}. In Section~6 of~\cite{KawarabayashiKKX2025} they asked (Question~2):
\begin{quote}
*Is there a polynomial function $f \colon \N \to \R$ such that for every directed graph $G$ and every positive integer $k$, $G$ contains a half-integral packing of $k$ directed odd cycles, or a set of at most $f(k)$ vertices meeting all directed odd cycles?*
\end{quote}
They observed in Section~1 that answering this requires either a polynomial Directed Grid Theorem or an approach that avoids the Directed Grid Theorem altogether. We take the second route.

**Theorem.** 
There exists an absolute constant $C > 0$ such that for every finite directed graph $G$ (without loops or parallel arcs; antiparallel arcs allowed) and every positive integer $k$, either $G$ contains a half-integral packing of $k$ simple directed odd cycles with pairwise distinct vertex sets (every vertex of $G$ belongs to at most $2$ of the $k$ cycles), or $G$ contains a set of at most $F(k)$ vertices intersecting every directed odd cycle of $G$, where
\[
F(1) = 0 \qquad \text{and} \qquad F(k) = C k^{29} (\log_2(k + 2))^{14} \quad (k \ge 2).
\]
In particular, setting the degree-$30$ polynomial $f(k) = 3 C \bigl(\frac{14}{e \ln 2}\bigr)^{14} k^{30}$, we have $F(k) \le f(k)$ for every positive integer $k$.

### Proof overview and imported ingredients

Our proof avoids directed grids completely and imports only four classical published results: Menger's theorem~\cite{Menger1927}, the symmetric Lov\'asz Local Lemma~\cite{ErdosLovasz1975}, the clique-minor density theorem of Kostochka~\cite{Kostochka1984} and Thomason~\cite{Thomason1984}, and the bipartite segment partitioning lemma of Masa\v{r}\'{\i}k et al.~\cite[Lemma~15]{MasarikMPRS2022}. We work in five self-contained stages. First (Section~(sec:step1)), strict convexity of $x \mapsto x^{c+1}$ replaces the tower-inducing $\alpha_k \leftarrow \alpha_{k-1}$ recursion by a single factor of $3k$, reducing Theorem~(thm:main) to digraphs obeying a robust unique-giant property $(\star_k)$ against deletions of size at most $s(k) = C_0 k^{28}(\log_2(k+2))^{14}$. Second (Section~(sec:step2)), the depth-first-search bramble path of~\cite[Lemma~4.3]{KawarabayashiKreutzer2015} and a sharpened $2p^2$-order sub-bramble partition (adapting~\cite[Lemma~1.3]{KawarabayashiKKX2025}) extract a simple path $P$ and a well-linked set $A \subseteq V(P)$ of size $p = p(78k)$ linked in both directions to every majority subset of a minimum transversal $T$. Third (Section~(sec:step3)), building on the constant-congestion brambles of Masa\v{r}\'{\i}k, Pilipczuk, Rz\k{a}\.{z}ewski, and Sorge~\cite{MasarikPRS2022}, the walkages of Campos, Lopes, Nogueira, and Sau~\cite{CamposLNS2026}, and the multipartite transversal idea of Reed and Wood~\cite{ReedWood2012}, we collapse the spine overhead to $p(w) = O(w^{14}(\log_2(w+2))^7)$ via linearized cycle untangling, finite-averaging subset selection, and an ear-walkage $K_w$-minor construction that produces a congestion-$2$ strong bramble of size $78k$ whose bags all meet $A$. Fourth (Section~(sec:step4)), greedily removing disjoint odd triples either finishes with $k$ distinct half-integral odd cycles or leaves $72k$ bags whose subgraph union $U$ is globally bipartite and tethered to every giant component after fewer than $18k$ deletions. Fifth (Section~(sec:step5)), in the bipartite double cover $D = G \times \Ktwo$, a first Menger call yields $18k$ disjoint odd-lift bridges, bramble-minimal shortening clears their interiors from the $36k$ remaining bags $\cB_r$, two directional arc-pruning rules protect $\cB_r$ while preserving every bridge, and a second Menger call plus degree-$2$ conflict selection closes $2k$ odd directed walks of vertex congestion at most~$2$.

**Remark.** 
In~\cite[Section~2]{KawarabayashiKKX2025}, a half-integral packing of $k$ directed odd cycles is an indexed family $(C_1, \dots, C_k)$ of simple directed odd cycles such that every vertex lies in at most two of them. In any such family $\{O_1, \dots, O_m\}$ of congestion at most~$2$, at most two indices can share the same non-empty vertex set $V(O_i)$, so whenever $m \ge 2k - 1$ we retain at least $\lceil (2k-1)/2 \rceil = k$ cycles with pairwise distinct vertex sets. Because Theorem~(thm:main) already yields $k$ cycles with pairwise distinct vertex sets, it establishes the polynomial bound under the indexed, distinct-cycle, and distinct-vertex-set conventions simultaneously.

### Conventions and notation

Throughout, $G = (V(G), E(G))$ is a finite simple directed graph: loops $(v, v)$ and parallel arcs are forbidden, while antiparallel arcs $(u, v)$ and $(v, u)$ are allowed. We write $[m] = \{1, \dots, m\}$ for $m \in \N$ ($[0] = \emptyset$), and all logarithms $\log_2$ are base~$2$.

A *directed walk* $W = (v_0, v_1, \dots, v_\ell)$ has $(v_{i-1}, v_i) \in E(G)$ for each $i \in [\ell]$; its *length* is $\ell \ge 0$, its endpoints are $\st(W) = v_0$ and $\en(W) = v_\ell$, and $V(W) = \{v_0, \dots, v_\ell\}$. When $\en(W) = \st(W')$, we denote concatenation by $W \cdot W'$. A walk is *closed* if $v_0 = v_\ell$ and *odd* if $\ell$ is odd. Every closed directed odd walk $W$ contains a simple directed odd cycle $O$ with $V(O) \subseteq V(W)$: by induction on $\ell$, if $v_0, \dots, v_{\ell-1}$ are distinct then $W$ itself is a simple directed odd cycle ($\ell \ge 3$ since $G$ is loopless), whereas a repeated vertex $v_a = v_b$ ($0 \le a < b < \ell$) splits $W$ into two strictly shorter closed walks whose lengths sum to $\ell$, one of which must be odd.

A digraph $H$ is *bipartite* if it admits a proper $2$-coloring $c \colon V(H) \to \{0, 1\}$ with $c(u) \neq c(v)$ for every $(u, v) \in E(H)$. A strongly connected digraph $H$ is bipartite if and only if it contains no directed odd cycle (fixing a root $r \in V(H)$, assigning to each vertex the parity of a walk from $r$ is well-defined and proper precisely when $H$ has no closed odd walk). A *directed odd cycle transversal* (DOCT) of $G$ is a set $S \subseteq V(G)$ meeting every simple directed odd cycle of $G$, equivalently making every strong component of $G - S$ bipartite. We write $\tau(G)$ for the minimum size of a DOCT of $G$, and $\nu_2(G)$ for the maximum size of a family of simple directed odd cycles in $G$ with pairwise distinct vertex sets and vertex congestion at most~$2$.

A *directed separation* of $G$ is a pair $(C, D)$ of subsets of $V(G)$ with $C \cup D = V(G)$ and no arc from $C \setminus D$ to $D \setminus C$; its *order* is $|C \cap D|$. By Menger's theorem~\cite{Menger1927}, for $X, Y \subseteq V(G)$ and $q \in \N$, there exists a *linkage* of order $q$ from $X$ to $Y$ (a family of $q$ pairwise vertex-disjoint simple directed paths starting in $X$ and ending in $Y$) if and only if every separation $(C, D)$ with $X \subseteq C$ and $Y \subseteq D$ satisfies $|C \cap D| \ge q$. A set $A \subseteq V(G)$ is *well-linked* in $G$ if for all $X, Y \subseteq A$ with $|X| = |Y| = q$, there is a linkage of order $q$ from $X$ to $Y$ in $G$.

A *strong bramble* in $G$ is a family $\cB$ of non-empty strongly connected subgraphs (*bags*) of $G$ such that $V(B) \cap V(B') \neq \emptyset$ for all $B, B' \in \cB$. Its *size* is $|\cB|$, its *order* is the minimum size of a vertex set meeting every bag in $\cB$, and its *congestion* is $\max_{v \in V(G)} |\{B \in \cB : v \in V(B)\}|$ (or $0$ if $V(G) = \emptyset$).

The *bipartite double cover* of $G$ is the digraph $D = G \times \Ktwo$ on $V(G) \times \{0, 1\}$ with arcs $((u, i), (v, 1 - i))$ for all $(u, v) \in E(G)$ and $i \in \{0, 1\}$, and projection $\pi(v, i) = v$. Whenever $K$ is strongly connected and non-bipartite, $K \times \Ktwo$ is strongly connected: given $(u, i), (v, j) \in V(K) \times \{0, 1\}$, we pick a directed odd cycle $O \subseteq K$ and walks $u \leadsto w \in V(O)$ and $w \leadsto v$ in $K$, and traverse $O$ either zero or one time to match the parity $j - i \pmod 2$, lifting to a walk $(u, i) \leadsto (v, j)$ in $K \times \Ktwo$.

For an undirected graph $H$, its *degeneracy* $\degen(H)$ is the maximum over all non-empty subgraphs $H' \subseteq H$ of the minimum degree $\delta(H')$ ($\degen(H) = 0$ if $V(H) = \emptyset$). For a family (or tagged disjoint union $\bigsqcup_a \cF_a$) $\cF$ of non-empty subgraphs or walks in $G$, we write $I(\cF)$ for its undirected *intersection graph* on $\cF$, joining distinct $F, F' \in \cF$ whenever $V(F) \cap V(F') \neq \emptyset$. In particular, for two families $\cA$ and $\cB$ of pairwise vertex-disjoint walks, $I(\cA \sqcup \cB)$ is bipartite with parts $\{1\} \times \cA$ and $\{2\} \times \cB$.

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

Let $k \ge 2$, assume the claim for all $1 \le k' < k$, and suppose for contradiction that some digraph $G$ satisfies $\nu_2(G) \le k - 1$ and $\tau(G) > F(k)$. We fix a minimum DOCT $T$ of $G$, so $|T| = \tau(G) > F(k)$. To check $(\star_k)$, take any $X \subseteq V(G)$ with $|X| \le s(k)$ and let $C_1, \dots, C_r$ be all non-bipartite strong components of $G - X$. Every directed odd cycle of $G - X$ lies inside some $C_i$, giving $\tau(G) \le |X| + \sum_{i=1}^r \tau(C_i)$.

If $r = 0$, then $\tau(G) \le |X| \le s(k) < 3k s(k) = F(k)$, a contradiction.

Suppose next that $r \ge 2$, and set $a_i = \nu_2(C_i)$ for $i \in [r]$. Each $C_i$ is strongly connected and non-bipartite, so $a_i \ge 1$. Because $C_1, \dots, C_r$ are pairwise vertex-disjoint, uniting optimal distinct-vertex-set half-integral packings across $C_1, \dots, C_r$ produces a valid packing in $G$, whence $\sum_{i=1}^r a_i \le \nu_2(G) \le k - 1$. This already rules out $k = 2$. For $k \ge 3$, every $i \in [r]$ satisfies $1 \le a_i \le (k - 1) - (r - 1) \le k - 2$, so $2 \le a_i + 1 \le k - 1 < k$. Applying our induction hypothesis to each $C_i$ (as $\nu_2(C_i) < a_i + 1$) and using monotonicity $L(a_i + 1) \le L(k)$, we obtain
\[
\tau(G) \le s(k) + \sum_{i=1}^r F(a_i + 1) \le C_0 L(k) \!\left(k^c + 3 \sum_{i=1}^r (a_i + 1)^{c+1}\right).
\]
We now verify that $k^c + 3 \sum_{i=1}^r (a_i + 1)^{c+1} \le 3 k^{c+1}$ whenever $k \ge 3$, $2 \le r \le k - 1$, $c \ge 1$, and positive integers $a_1, \dots, a_r$ satisfy $\sum_{i=1}^r a_i \le k - 1$. Increasing $a_1$ until $\sum_{i=1}^r a_i = k - 1$ only increases the sum, and by strict convexity of $x \mapsto x^{c+1}$ on $[0, \infty)$, shifting $(a_i, a_j) \mapsto (a_i + 1, a_j - 1)$ whenever $a_i \ge a_j \ge 2$ strictly increases $(a_i + 1)^{c+1} + (a_j + 1)^{c+1}$. Thus
\[
\sum_{i=1}^r (a_i + 1)^{c+1} \le g(r), \qquad \text{where } g(r) = (k - r + 1)^{c+1} + (r - 1) 2^{c+1}.
\]
Since $g''(r) = c(c+1)(k - r + 1)^{c-1} > 0$ on $[2, k - 1]$, $g$ achieves its maximum on $[2, k - 1]$ at $r = 2$ or $r = k - 1$. At $r = 2$, using $(1 - 1/k)^c \le 1 - 1/k$ and $(2/k)^c \le 2/k$ (valid for $k \ge 3$ and $c \ge 1$), we compute
\begin{align*}
k^{c+1} - g(2)
  &= k^c \!\left(k - (k - 1)\!\left(1 - \frac{1}{k}\right)^c - 2\!\left(\frac{2}{k}\right)^c\right) \\
  &\ge k^c \!\left(k - \frac{(k - 1)^2}{k} - \frac{4}{k}\right) = \left(2 - \frac{5}{k}\right) k^c \ge \frac{1}{3} k^c.
\end{align*}
At $r = k - 1$, the case $k = 3$ reduces to $r = 2$, while for $k \ge 4$ we have $(2/k)^c \le 2/k$ and $k - 4 + 4/k \ge 1$, so
\[
k^{c+1} - g(k - 1) = k^c \!\left(k - 2(k - 1)\!\left(\frac{2}{k}\right)^c\right) \ge k^c \!\left(k - 4 + \frac{4}{k}\right) \ge k^c > \frac{1}{3} k^c.
\]
In both cases $k^c + 3 g(r) \le 3 k^{c+1}$, forcing $\tau(G) \le 3 C_0 k^{c+1} L(k) = F(k)$, a contradiction.

Therefore $r = 1$, so $G - X$ has a unique non-bipartite strong component $C_X$. Because $X \cup (T \cap V(C_X))$ is a DOCT of $G$, minimality of $T$ implies $|T| \le |X| + |T \cap V(C_X)|$. Since $|T| > F(k) = 3k s(k) \ge 6 s(k)$ for $k \ge 2$, we conclude
\[
|T \cap V(C_X)| \ge |T| - |X| \ge |T| - s(k) > \frac{5}{6} |T| > \frac{|T|}{2}.
\]
Thus $G$ satisfies $(\star_k)$, so our hypothesis gives $\nu_2(G) \ge k$, contradicting $\nu_2(G) \le k - 1$.

## A Well-Linked Path Spine Linked to $T$

Under property $(\star_k)$, the giant non-bipartite components $C_X$ form a high-order strong bramble. A short depth-first-search argument of Kawarabayashi and Kreutzer finds a single simple path intersecting every bag of any strong bramble; we include the proof to keep our exposition self-contained.

**Lemma (Kawarabayashi and Kreutzer~{\cite[Lemma~4.3).** {KawarabayashiKreutzer2015}}]
For every non-empty strong bramble $\cB$ in a finite digraph $G$, there exists a simple directed path $P$ in $G$ such that $V(P) \cap V(B) \neq \emptyset$ for every $B \in \cB$.

**Proof.** 
We run depth-first search on $G$, maintaining the active stack $P$ (always a simple directed path), the set $D$ of popped vertices, and the set $U = V(G) \setminus (V(P) \cup D)$ of unvisited vertices. Initially $P$ is empty, $D = \emptyset$, and $U = V(G)$. At each step, if $P$ is empty we push any vertex of $U$ onto $P$; else if the top vertex $x$ of $P$ has an out-neighbor $u \in U$ we push $u$ onto $P$; otherwise we pop $x$ from $P$ into $D$. Because a vertex is popped only when none of its out-neighbors remain in $U$, no arc ever runs from $D$ to $U$, and eventually $D = V(G)$.

Let $t \ge 1$ be the first step after which some bag $B^* \in \cB$ satisfies $V(B^*) \subseteq D$. Step~$t$ pops some vertex $x$ from the stack $P_-$ into $D_-$, leaving $D_+ = D_- \cup \{x\}$ and $U_+ = U_-$. If any $B \in \cB$ were disjoint from $V(P_-)$, then $V(B) \subseteq D_- \cup U_-$ with no arc from $D_-$ to $U_-$, so strong connectivity of $B$ would force either $V(B) \subseteq D_-$ (contradicting minimality of $t$) or $V(B) \subseteq U_- = U_+$ (disjoint from $V(B^*) \subseteq D_+$, contradicting $V(B) \cap V(B^*) \neq \emptyset$). Hence $P_-$ meets every bag of $\cB$.

Slicing this path greedily into $2p$ consecutive sub-brambles of order $p$ yields our well-linked spine; this sharpens the $2p(p+1)$ order threshold of~\cite[Lemma~1.3]{KawarabayashiKKX2025} to $2p^2$ under $(\star_k)$.

**Lemma.** 
Let $p \ge 1$ be an integer, and suppose $G$ satisfies $(\star_k)$ with $s(k) \ge 2p^2$. Then there exist a simple directed path $P$ in $G$ and a subset $A \subseteq V(P)$ of size $|A| = p$ such that $A$ is well-linked in $G$, and for every $Z \subseteq T$ with $|Z| \ge |T|/2$, there exist a linkage of order $p$ from $A$ to $Z$ and a linkage of order $p$ from $Z$ to $A$ in $G$.

**Proof.** 
We set $\cB_T = \{C_X : X \subseteq V(G),\; |X| < 2p^2\}$. Since $2p^2 - 1 < s(k)$, property $(\star_k)$ guarantees that each $C_X \in \cB_T$ is strongly connected and satisfies $|T \cap V(C_X)| > |T|/2$. Any two bags of $\cB_T$ therefore intersect inside $T$, so $\cB_T$ is a strong bramble, and its order is at least $2p^2$ because any set $Y$ of size less than $2p^2$ misses $C_Y \in \cB_T$.

By Lemma~(lem:dfs-path), we fix a simple directed path $P$ meeting every bag of $\cB_T$. Appending a single vertex $z$ to a subpath of $P$ raises the order of the sub-bramble of bags meeting it by at most~$1$, since $\{z\}$ covers all newly met bags. We therefore greedily extract $2p$ pairwise vertex-disjoint consecutive non-empty subpaths $P_1, \dots, P_{2p}$ along $P$ (with $\st(P_{i+1})$ immediately following $\en(P_i)$ on $P$) and sub-brambles $\cB_1, \dots, \cB_{2p} \subseteq \cB_T$ such that each $\cB_i$ consists of all bags of $\cB_T$ disjoint from $\bigcup_{j < i} V(P_j)$ and meeting $V(P_i)$, and has order exactly~$p$. Indeed, after step $i < 2p$, any cover of $\cB_T \setminus \bigcup_{j \le i} \cB_j$ together with minimum covers of $\cB_1, \dots, \cB_i$ covers $\cB_T$, so the remaining bramble has order at least $2p^2 - i p \ge p$; scanning along the suffix of $P$ after $P_i$ until the order of newly met bags first reaches $p$ defines $P_{i+1}$ and $\cB_{i+1}$.

We put $a_i = \st(P_{2i})$ for $i \in [p]$ and $A = \{a_1, \dots, a_p\}$. Both $\{V(P_{2i})\}_{i=1}^p$ and $\{V(P_{2j-1}) \cup \{a_j\}\}_{j=1}^p$ are families of $p$ pairwise disjoint vertex sets, and $P$ contains an arc from $\en(P_{2j-1})$ to $a_j$ for every $j \in [p]$.

To verify that $A$ is well-linked, take $X, Y \subseteq A$ with $|X| = |Y| = q \le p$, and suppose for contradiction that a directed separation $(C, D)$ has $X \subseteq C$, $Y \subseteq D$, and $|C \cap D| < q$. By the pigeonhole principle, some $a_i \in X$ satisfies $V(P_{2i}) \cap (C \cap D) = \emptyset$ and some $a_j \in Y$ satisfies $(V(P_{2j-1}) \cup \{a_j\}) \cap (C \cap D) = \emptyset$. Since $|C \cap D| < q \le p$ and $\cB_{2i}, \cB_{2j-1}$ each have order $p$, we can pick bags $B_1 \in \cB_{2i}$ and $B_2 \in \cB_{2j-1}$ both disjoint from $C \cap D$. Because $B_1$ and $B_2$ are strongly connected and intersect, $B_1 \cup B_2$ is strongly connected; walking from $a_i \in X \setminus D$ along $P_{2i}$ into $B_1 \cup B_2$ and out along $P_{2j-1}$ to $a_j \in Y \setminus C$ yields a directed path from $C \setminus D$ to $D \setminus C$ in $G - (C \cap D)$, a contradiction.

For the linkages with $Z$, let $Z \subseteq T$ have $|Z| \ge |T|/2$. If a separation $(C, D)$ has $A \subseteq C$, $Z \subseteq D$, and $|C \cap D| < p$, then we pick $i \in [p]$ with $V(P_{2i}) \cap (C \cap D) = \emptyset$ and $B \in \cB_{2i}$ disjoint from $C \cap D$. Because $a_i \in C \setminus D$ reaches $B$ along $P_{2i}$ and $B$ is strongly connected in $G - (C \cap D)$, we get $V(B) \subseteq C \setminus D$, forcing $V(B) \cap Z = \emptyset$, contradicting $|V(B) \cap T| > |T|/2$ and $|Z| \ge |T|/2$. Symmetrically, any separation $(C, D)$ with $Z \subseteq C$, $A \subseteq D$, and $|C \cap D| < p$ avoids $V(P_{2j-1}) \cup \{a_j\}$ for some $j \in [p]$ and avoids some $B \in \cB_{2j-1}$, forcing $V(B) \subseteq D \setminus C$ and again contradicting $V(B) \cap Z \neq \emptyset$. Menger's theorem provides both linkages.

## Congestion-$2$ Strong Brambles via Ear-Walkages

In this section we turn a well-linked set $A$ on a simple directed path $P$ into a congestion-$2$ strong bramble whose bags all meet $A$, with polynomial spine size $p(w) = O(w^{14}(\log_2(w+2))^7)$. We build on the constant-congestion bramble methods of Masa\v{r}\'{\i}k, Pilipczuk, Rz\k{a}\.{z}ewski, and Sorge~\cite{MasarikPRS2022} and the walkage framework of Campos, Lopes, Nogueira, and Sau~\cite{CamposLNS2026}, while keeping our proof completely self-contained and introducing three structural collapses (linearized cycle untangling, finite-averaging subset selection, and ear-walkage $K_w$-minor construction) that replace the strong-system recursion of~\cite{CamposLNS2026} and cut the spine exponent from~$48$ to~$14$.

### Imported black boxes and auxiliary combinatorial lemmas

We state our two published extremal graph theory black boxes once in local notation.

**Proposition (Kostochka~{\cite{Kostochka1984}}, Thomason~{\cite{Thomason1984}}).** 
There exists an absolute constant $c_0 \ge 1$ such that every non-empty undirected graph of average degree at least $c_0 \, t \sqrt{\log_2(t + 1)}$ contains $K_t$ as a minor.

**Proposition (Masa\v{r}\'{\i}k et al.~{\cite[Lemma~15).** {MasarikMPRS2022}}]
For integers $s, r \ge 1$, set $d_P(s, r) = 2^9 s r = 512 s r$. Let $H$ be a bipartite graph with linearly ordered bipartition classes $X = (x_1, \dots, x_a)$ and $Y = (y_1, \dots, y_b)$. If $\delta(H) \ge d_P(s, r)$, then there exist pairwise disjoint contiguous segments $X_1, \dots, X_s$ of $X$ and pairwise disjoint contiguous segments $Y_1, \dots, Y_s$ of $Y$ such that $H[X_i \cup Y_i]$ has average degree at least $r$ for every $i \in [s]$.

We next record three brief auxiliary lemmas: the standard average-to-minimum degree trimming, a self-contained Lov\'asz Local Lemma proof of the multipartite independent transversal lemma of Reed and Wood~\cite[Lemma~4.3]{ReedWood2012} (avoiding any confusion between degeneracy and maximum degree), and a spine-tracking variant of the dense closed-walk bramble lemma of Masa\v{r}\'{\i}k et al.~\cite[Lemma~3.1]{MasarikPRS2022}.

**Lemma.** 
Every non-empty undirected graph $H$ of average degree $d > 0$ contains a non-empty subgraph of minimum degree strictly greater than $d/2$.

**Proof.** 
Deleting a vertex of degree at most $d/2$ from an $n$-vertex graph with $2|E| \ge n d$ leaves $2|E'| \ge n d - d = (n - 1) d$, preserving average degree at least $d > 0$. Iterating until no such vertex exists terminates at a non-empty subgraph of minimum degree strictly exceeding $d/2$.

**Lemma.** 
For integers $d \ge 0$ and $r \ge 1$, define $\ell_T(d, r) = \max(1, \lceil 16 e (r - 1) d \rceil)$. Let $H$ be an undirected graph with pairwise disjoint vertex subsets $V_1, \dots, V_r$ of size at least $\ell_T(d, r)$ such that $\degen(H[V_i \cup V_j]) \le d$ for all distinct $i, j \in [r]$. Then $H$ contains an independent set $\{v_1, \dots, v_r\}$ with $v_i \in V_i$ for each $i \in [r]$.

**Proof.** 
The cases $r = 1$ or $d = 0$ are immediate. Assume $r \ge 2$ and $d \ge 1$, and trim each $V_i$ to size $M = \lceil 16 e (r - 1) d \rceil$. Since $H[V_i \cup V_j]$ is $d$-degenerate on $2M > d$ vertices, it has at most $2 d M - \binom{d+1}{2} < 2 d M$ edges. Summing over $j \neq i$ gives $\sum_{v \in V_i} \deg_{V \setminus V_i}(v) < 2 d (r - 1) M$, so strictly fewer than $M/2$ vertices of $V_i$ have more than $\Delta = 4 d (r - 1)$ neighbors in $\bigcup_{j \neq i} V_j$. Discarding those high-degree vertices and trimming leaves subsets $V'_i \subseteq V_i$ of common size $m = \lceil M/2 \rceil \ge 8 e (r - 1) d = 2 e \Delta$ in which every vertex has at most $\Delta$ neighbors in other parts.

We select $v_i \in V'_i$ independently and uniformly at random for each $i \in [r]$. For each cross-edge $e = \{x, y\}$ ($x \in V'_i$, $y \in V'_j$, $i \neq j$), the bad event $E_e = \{v_i = x \text{ and } v_j = y\}$ has probability $p = 1/m^2$ and is mutually independent of all events $E_{e'}$ whose endpoints lie outside $V'_i \cup V'_j$. The number of other cross-edges meeting $V'_i \cup V'_j$ is at most $D = 2 m \Delta - 1$. Since $e p (D + 1) = 2 e \Delta / m \le 1$, the symmetric Lov\'asz Local Lemma~\cite{ErdosLovasz1975} guarantees $\Pr[\bigcap_e \overline{E_e}] > 0$, giving the desired independent transversal.

**Lemma.** 
With $c_0 \ge 1$ from Proposition~(prop:kostochka), define
\[
d_K(t) = \max\!\left(2,\; \left\lceil c_0 \, t \sqrt{\log_2(t + 1)} \right\rceil\right) \qquad (t \ge 1).
\]
Let $G$ be a digraph, $A \subseteq V(G)$, and $\cZ$ be a family of closed directed walks in $G$ of congestion at most $c$ such that $V(Z) \cap A \neq \emptyset$ for every $Z \in \cZ$. If $\degen(I(\cZ)) \ge d_K(t)$, then $G$ contains a strong bramble $\cB_0$ of size $t$ and congestion at most $c$ such that $V(B) \cap A \neq \emptyset$ for every $B \in \cB_0$.

**Proof.** 
We pick a non-empty subgraph of $I(\cZ)$ whose minimum (hence average) degree is at least $d_K(t)$, which is at least $c_0 t \sqrt{\log_2(t+1)}$. By Proposition~(prop:kostochka), $I(\cZ)$ contains $K_t$ as a minor: pairwise disjoint non-empty branch sets $\cZ_1, \dots, \cZ_t \subseteq \cZ$ such that each $I(\cZ_i)$ is connected and there is an edge of $I(\cZ)$ between $\cZ_i$ and $\cZ_j$ for all $1 \le i < j \le t$. Setting $B_i = \bigcup_{Z \in \cZ_i} Z$ yields $t$ strongly connected subgraphs that pairwise intersect, all meet $A$, and inherit vertex congestion at most $c$ from $\cZ$.

### Walkages, linearized untangling, and the bowtie lemma

Fix a digraph $G$ and a set $A \subseteq V(G)$. A *walkage* $\cW = \{W_1, \dots, W_w\}$ is a set of pairwise vertex-disjoint directed walks in $G$. It is *closed* if every $W_i$ is closed, *meets $A$* if $V(W_i) \cap A \neq \emptyset$ for all $i \in [w]$, and is *$\ell$-linked inside $A$* if each $W_i$ contains a set $A_i \subseteq V(W_i) \cap A$ of size at least $\ell$ such that $\bigcup_{i=1}^w A_i$ is well-linked in $G$.

A *threaded walkage* $(\cW, \cT)$ on $\cW = \{W_1, \dots, W_\ell\}$ ($\ell \ge 1$) consists of a walkage $\cT = \{T_1, \dots, T_{\ell-1}\}$ ($\cT = \emptyset$ if $\ell = 1$) satisfying $\st(T_i) = \en(W_i)$ and $\en(T_i) = \st(W_{i+1})$ for all $i \in [\ell - 1]$. For $1 \le i \le j \le \ell$, we denote the concatenated walk by $\cW(i, j) = W_i \cdot T_i \cdot W_{i+1} \cdots T_{j-1} \cdot W_j$. The pair $(\cW, \cT)$ is *untangled* if every thread $T_i$ meets $\bigcup_{r=1}^\ell V(W_r)$ only inside $V(W_i) \cup V(W_{i+1})$; we call $\cW$ *untangled* if it admits an untangled threading. A walkage $\cW = \{W_1, \dots, W_\ell\}$ is *$c$-cyclic* if there exists a family $\cZ = \{Z_1, \dots, Z_\ell\}$ of closed walks of vertex congestion at most $c$ such that each $Z_i$ contains $W_i$ as a contiguous subwalk; when $c = 1$ (so $\cZ$ is a closed walkage), $\cW$ is *cyclic*. A walkage is *structured* if it is cyclic or untangled.

We collect three closure properties of untangled walkages. Part~(3) is the geometric heart of our ear-walkage collapse: concatenating each odd-indexed walk with its outgoing thread turns an untangled linkage from $W_i$ to $W_j$ into an untangled family of *ears* starting and ending in $W_i$ while visiting $W_j$.

**Lemma.** 
Let $(\cW, \cT)$ be an untangled threaded walkage on $\cW = \{W_1, \dots, W_\ell\}$.

- For any $1 \le a_1 \le b_1 < a_2 \le b_2 < \dots < a_m \le b_m \le \ell$, the family $\{\cW(a_j, b_j)\}_{j=1}^m$ is a walkage; if $b_j + 1 = a_{j+1}$ for all $j \in [m - 1]$, it is untangled with threads $\{T_{b_j}\}_{j=1}^{m-1}$.

- Every subwalkage $\cW' = \{W_{b_1}, \dots, W_{b_m}\} \subseteq \cW$ ($1 \le b_1 < \dots < b_m \le \ell$) is untangled.

- If $\ell = 2u$ ($u \ge 1$), then the $u$ walks $U_r = W_{2r-1} \cdot T_{2r-1}$ ($r \in [u]$) form an untangled walkage (threaded by $\widehat{T}_r = W_{2r} \cdot T_{2r}$ for $r \in [u - 1]$), where each $U_r$ satisfies $\st(U_r) = \st(W_{2r-1})$, $\en(U_r) = \st(W_{2r})$, and $\en(W_{2r-1}) \in V(U_r)$.

**Proof.** 
For~(1), because $\cW$ and $\cT$ are each walkages, any vertex shared by $\cW(a_i, b_i)$ and $\cW(a_j, b_j)$ ($i \neq j$) lies in $V(W_r) \cap V(T_s)$ for some $a_i \le r \le b_i$ and $a_j \le s \le b_j - 1$, forcing $r \notin \{s, s + 1\}$, contradicting untangledness. When $b_j + 1 = a_{j+1}$ for all $j$, each $T_{b_j}$ meets $\cW$ only in $W_{b_j}$ and $W_{a_{j+1}}$, so $\{T_{b_j}\}_{j=1}^{m-1}$ is an untangled threading.

For~(2), we stitch the threads $\tilde{T}_r = T_{b_r} \cdot W_{b_r+1} \cdot T_{b_r+1} \cdots W_{b_{r+1}-1} \cdot T_{b_{r+1}-1}$ for $r \in [m - 1]$. Because these use pairwise disjoint index ranges $(b_r, b_{r+1})$ of $\cW$ and $[b_r, b_{r+1})$ of $\cT$, untangledness of $(\cW, \cT)$ ensures that $\{\tilde{T}_r\}_{r=1}^{m-1}$ is a walkage meeting $\bigcup_{j=1}^m V(W_{b_j})$ only in $V(W_{b_r}) \cup V(W_{b_{r+1}})$.

For~(3), take $1 \le r < r' \le u$. We have $V(W_{2r-1}) \cap V(W_{2r'-1}) = \emptyset$ and $V(T_{2r-1}) \cap V(T_{2r'-1}) = \emptyset$. By untangledness of $(\cW, \cT)$, $T_{2r-1}$ meets $\cW$ only in $W_{2r-1}$ and $W_{2r}$ (both disjoint from $W_{2r'-1}$ since $2r' - 1 > 2r$), and $T_{2r'-1}$ meets $\cW$ only in $W_{2r'-1}$ and $W_{2r'}$ (both disjoint from $W_{2r-1}$ since $2r - 1 < 2r' - 1$). Thus $\{U_r\}_{r=1}^u$ is a walkage. The exact same index separation shows that $\{\widehat{T}_r\}_{r=1}^{u-1}$ is a walkage with $\st(\widehat{T}_r) = \st(W_{2r}) = \en(U_r)$, $\en(\widehat{T}_r) = \st(W_{2r+1}) = \st(U_{r+1})$, and each $\widehat{T}_r$ meeting $\bigcup_{m=1}^u V(U_m)$ only in $V(U_r) \cup V(U_{r+1})$. The endpoint properties follow directly from the definition of $T_{2r-1}$.

Instead of splitting a threaded walkage quadratically, greedy earliest-right-endpoint selection decomposes it linearly into closed walks of congestion~$2$ and disjoint untangled gaps whose sizes sum to $m - \ell$.

**Lemma.** 
Let $(\cW, \cT)$ be a threaded walkage of size $m \ge 1$. Then there exist an integer $\ell \ge 0$, a family of $\ell$ closed directed walks in $G$ of vertex congestion at most~$2$ each containing a distinct walk of $\cW$, and $\ell + 1$ (possibly empty) untangled subwalkages of $\cW$ whose sizes sum to $m - \ell$. In particular, if every untangled subwalkage of $\cW$ has size at most $u - 1$ ($u \ge 1$), then $m \le \max(\ell, 1)(2u - 1)$.

**Proof.** 
Write $\cW = \{W_1, \dots, W_m\}$, and call $\cW(i, j)$ ($1 \le i < j \le m$) *useful* if it contains a closed subwalk containing some $W_r$ ($i \le r \le j$) entirely. If an interval $[a, b] \subseteq [m]$ contains no useful $\cW(i', j')$ ($a \le i' < j' \le b$), then $\{W_a, \dots, W_b\}$ is untangled with threads $\{T_a, \dots, T_{b-1}\}$: any vertex $v \in V(T_c) \cap V(W_r)$ with $a \le c < b$ and $r \in [a, b] \setminus \{c, c+1\}$ would form a closed walk from $v$ to $v$ inside $\cW(r, c+1)$ containing $W_{r+1}$ (if $r < c$) or inside $\cW(c, r)$ containing $W_{c+1}$ (if $r > c + 1$), contradicting the absence of useful subwalks.

We greedily select useful walks $I_1 = \cW(i_1, j_1), \dots, I_\ell = \cW(i_\ell, j_\ell)$ by choosing $I_1$ to minimize $j_1$, and iteratively choosing $I_{r+1}$ with $i_{r+1} > j_r$ to minimize $j_{r+1}$ until no such useful walk remains. Because $[i_1, j_1], \dots, [i_\ell, j_\ell]$ are pairwise disjoint, no member of $\cW \cup \cT$ appears in two $I_r$'s, so the $\ell$ witnessing closed subwalks have vertex congestion at most~$2$ and contain pairwise distinct walks of $\cW$. Putting $j_0 = 0$ and $j_{\ell+1} = m + 1$, minimality of each $j_{r+1}$ (and termination at $r = \ell$) guarantees that none of the $\ell + 1$ intervals $[j_r + 1, j_{r+1} - 1]$ ($0 \le r \le \ell$) contains a useful walk. Our observation therefore yields $\ell + 1$ untangled subwalkages of $\cW$ whose sizes sum to $\sum_{r=0}^\ell (j_{r+1} - j_r - 1) = m - \ell$. If each has size at most $u - 1$, then $m - \ell \le (\ell + 1)(u - 1)$, giving $m \le u - 1 \le 2u - 1$ when $\ell = 0$ and $m \le \ell u + u - 1 \le \ell(2u - 1)$ when $\ell \ge 1$.

From any large $c$-cyclic walkage, degeneracy of the intersection graph immediately separates a strong bramble from a clean cyclic subwalkage.

**Lemma.** 
Set $w_C(t, s) = s \, d_K(t)$. If $\cW$ is a $c$-cyclic walkage of size $w \ge w_C(t, s)$ meeting $A$, then $G$ contains either a strong bramble of size $t$ and congestion at most $c$ whose bags all meet $A$, or a cyclic subwalkage of $\cW$ of size $s$ witnessed by a sub-collection of the original closed walks.

**Proof.** 
Let $\cZ$ be the $w$ witnessing closed walks of congestion at most $c$, each containing a distinct walk of $\cW$ and therefore meeting $A$. If $\degen(I(\cZ)) \ge d_K(t)$, Lemma~(lem:dense-bramble) gives the desired strong bramble. Otherwise $I(\cZ)$ is $(d_K(t) - 1)$-degenerate, so repeatedly picking a minimum-degree vertex and deleting it with its neighbors removes at most $d_K(t)$ vertices per step and leaves an independent set of size at least $w / d_K(t) \ge s$, giving our cyclic subwalkage.

Next is the bowtie lemma: whenever an untangled walkage and a structured walkage intersect with high degeneracy, Proposition~(prop:mmprs) slices them into disjoint dense segment pairs, each yielding a closed walk that traverses a full walk from both families.

**Lemma.** 
Set $d_B(t, s) = d_P(w_C(t, s), 4) = 2048 s \, d_K(t)$. Let $\cW$ be an untangled walkage meeting $A$ and $\cS$ be a structured walkage in $G$. If $\degen(I(\cW \sqcup \cS)) \ge d_B(t, s)$, then $G$ contains either a strong bramble of size $t$ and congestion at most~$2$ whose bags all meet $A$, or cyclic subwalkages of $\cW$ and $\cS$ of size $s$, witnessed by a closed walkage of size $s$ in which each closed walk contains a distinct walk of $\cW$ and a distinct walk of $\cS$.

**Proof.** 
Set $q = w_C(t, s)$ and choose a non-empty subgraph $H$ of the bipartite graph $I(\cW \sqcup \cS)$ of minimum degree at least $d_B(t, s) = d_P(q, 4)$. We order $\cW$ along its untangled concatenation $W$, and order $\cS$ along its untangled concatenation $S$ (if $\cS$ is untangled) or arbitrarily (if $\cS$ is cyclic), inducing linear orders on $\cW \cap V(H)$ and $\cS \cap V(H)$. Proposition~(prop:mmprs) with $r = 4$ gives pairwise disjoint contiguous segments $X_1, \dots, X_q$ of $\cW \cap V(H)$ and $Y_1, \dots, Y_q$ of $\cS \cap V(H)$ such that each $H[X_i \cup Y_i]$ has average degree at least~$4$. By Lemma~(lem:avg-to-min), each $H[X_i \cup Y_i]$ contains a non-empty subgraph $H_i$ with $\delta(H_i) > 2$, hence $\delta(H_i) \ge 3$. Because $X_1, \dots, X_q$ are pairwise disjoint segments in the induced order on $\cW \cap V(H)$, their convex-hull index intervals along $\cW$ are pairwise disjoint, and likewise for $Y_1, \dots, Y_q$ along $\cS$ when $\cS$ is untangled.

We form $q$ closed walks $\cZ = \{C_1, \dots, C_q\}$ of vertex congestion at most~$2$ such that each $C_i$ contains a walk of $X_i \subseteq \cW$ (hence meets $A$) and a walk of $Y_i \subseteq \cS$. If $\cS$ is untangled, let $S_3^i$ be the last walk of $Y_i \cap V(H_i)$ along $S$. Since $\delta(H_i) \ge 3$, $S_3^i$ has three neighbors $W_1^i < W_2^i < W_3^i$ in $X_i \cap V(H_i)$, and $W_3^i$ has at least two neighbors $S_1^i < S_2^i$ in $Y_i \cap V(H_i)$ strictly preceding $S_3^i$. Picking $u_i \in V(W_1^i) \cap V(S_3^i)$ and $v_i \in V(W_3^i) \cap V(S_1^i)$, we let $C_W^i$ be the subwalk of $W$ from $u_i$ to $v_i$ (containing $W_2^i$) and $C_S^i$ be the subwalk of $S$ from $v_i$ to $u_i$ (containing $S_2^i$). By Lemma~(lem:untangled-ops)(1), $\{C_W^i\}_{i=1}^q$ and $\{C_S^i\}_{i=1}^q$ are walkages, so $C_i = C_W^i \cdot C_S^i$ has congestion at most~$2$.

If instead $\cS$ is cyclic, witnessed by a closed walkage $\{Z(S') : S' \in \cS\}$, we pick any $S^i \in Y_i \cap V(H_i)$, three neighbors $W_1^i < W_2^i < W_3^i$ of $S^i$ in $X_i \cap V(H_i)$, $u_i \in V(W_1^i) \cap V(S^i)$, and $v_i \in V(W_3^i) \cap V(S^i)$. We let $C_W^i$ be the subwalk of $W$ from $u_i$ to $v_i$ (containing $W_2^i$), and let $R_i$ start at $v_i$ on $Z(S^i)$, traverse $Z(S^i)$ twice back to $v_i$, and continue along $Z(S^i)$ to $u_i$; then $R_i$ contains $S^i$ as a contiguous subwalk and has $V(R_i) = V(Z(S^i))$. Since $\{C_W^i\}_{i=1}^q$ is a walkage and $\{V(R_i)\}_{i=1}^q$ are pairwise disjoint, $C_i = C_W^i \cdot R_i$ again has congestion at most~$2$.

Applying Lemma~(lem:declutter) to the $2$-cyclic subwalkage of $\cW$ witnessed by $\cZ$ completes the proof.

Combining Lemma~(lem:untangle) with a return linkage across a full cycle decomposition structures any well-linked walkage with only a linear factor in $u$.

**Lemma.** 
For integers $t, s, u \ge 1$, define $w_S(t, s, u) = (w_C(t, s) - 1)(2u - 1) + 1$. If $\cW$ is a walkage of size $w \ge w_S(t, s, u)$ meeting $A$ such that $\st(\cW) \cup \en(\cW)$ is well-linked, then $G$ contains either a strong bramble of size $t$ and congestion at most~$2$ whose bags all meet $A$, a cyclic subwalkage of $\cW$ of size $s$, or an untangled subwalkage of $\cW$ of size $u$.

**Proof.** 
Set $s_0 = w_C(t, s)$. By well-linkedness, we fix a linkage $\cT$ of size $w$ from $\en(\cW)$ to $\st(\cW)$. We form the auxiliary $1$-regular directed bipartite graph on the tagged disjoint union $(\{1\} \times \st(\cW)) \sqcup (\{2\} \times \en(\cW))$ with arcs $(1, \st(W)) \to (2, \en(W))$ for $W \in \cW$ and $(2, \st(T)) \to (1, \en(T))$ for $T \in \cT$. This digraph decomposes into $q$ vertex-disjoint directed cycles $K_1, \dots, K_q$, where $K_r$ alternates $m_r \ge 1$ walks of $\cW$ and $m_r$ walks of $\cT$, with $\sum_{r=1}^q m_r = w$.

Deleting one walk of $\cT$ from each $K_r$ leaves a threaded walkage of size $m_r$. We apply Lemma~(lem:untangle) to each $K_r$. If any $K_r$ yields an untangled subwalkage of size at least $u$, we are done. Otherwise each $K_r$ satisfies $m_r \le \max(\ell_r, 1)(2u - 1)$ and furnishes $c_r = \max(\ell_r, 1)$ closed walks of congestion at most~$2$ containing distinct walks of $\cW \cap K_r$ (taking the $\ell_r$ closed walks of Lemma~(lem:untangle) if $\ell_r \ge 1$, or the closed concatenation of all $2 m_r$ walks in $K_r$ if $\ell_r = 0$). Because $K_1, \dots, K_q$ partition both $\cW$ and $\cT$, collecting these closed walks across all $r \in [q]$ gives a $2$-cyclic subwalkage of $\cW$ of size
\[
\sum_{r=1}^q c_r \ge \left\lceil \frac{1}{2u - 1} \sum_{r=1}^q m_r \right\rceil = \left\lceil \frac{w}{2u - 1} \right\rceil \ge s_0 = w_C(t, s).
\]
Lemma~(lem:declutter) now finishes the proof.

### Finite-averaging cyclic walkages and the ear-bramble theorem

To convert an untangled walkage into a closed walkage, each walk $W_i$ sends a return linkage $\cQ_i$ from its tail back to its head. Rather than bounding cross-intersections via an auxiliary conflict graph, we pick a uniform random subset $S$ of size $4w - 2$ among $2K_0 + 1$ walks: the expected cross-traffic of each $\cQ'_i$ into $\{W_j : j \in S \setminus \{i\}\}$ drops below half its size, so Markov's inequality immediately leaves $2w - 1$ mutually clean walks.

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
and define $\ell_*(t, \ell, w) = \ell + 2 w_S(t, s', u')$ and $w_*(t, w) = 2 K_0 + 1 = 4(4w - 3)(D_0 - 1) + 1$. Let $\cW = \{W_1, \dots, W_{w'}\}$ be an untangled walkage of size $w' \ge w_*(t, w)$ in which each $W_i$ carries an ordered sequence $A_i = (a_{i,1}, \dots, a_{i,\ell'})$ of $\ell' \ge \ell_*(t, \ell, w)$ distinct vertices in $V(W_i) \cap A$ occurring at strictly increasing positions $\tau_i(a_{i,1}) < \dots < \tau_i(a_{i,\ell'})$ along $W_i$, such that $A_{\cW} = \bigcup_{i=1}^{w'} A_i$ is well-linked. Then $G$ contains either a strong bramble of size $t$ and congestion at most~$2$ whose bags all meet $A$, or a closed walkage $\cW'' = \{W''_1, \dots, W''_w\}$ of size $w$ such that each $W''_r$ contains a block of $\ell$ vertices from some $A_{j_r}$ (with distinct $j_1, \dots, j_w \in [w']$) whose union is well-linked.

**Proof.** 
Trimming $\cW$ to its first $w_*(t, w)$ walks (still untangled by Lemma~(lem:untangled-ops)(2)), we may assume $w' = 2K_0 + 1$. Set $m = w_S(t, s', u')$. For each $i \in [w']$, we split $A_i$ into the disjoint blocks $A_i^- = \{a_{i,1}, \dots, a_{i,m}\}$, $A_i^0 = \{a_{i,m+1}, \dots, a_{i,m+\ell}\}$, and $A_i^+ = \{a_{i,\ell'-m+1}, \dots, a_{i,\ell'}\}$. By well-linkedness of $A_{\cW}$, we fix a linkage $\cQ_i$ of size $m$ from $A_i^+$ to $A_i^-$; every walk in $\cQ_i$ meets $A$, and $\st(\cQ_i) \cup \en(\cQ_i) \subseteq A_{\cW}$ is well-linked.

We apply Lemma~(lem:structure) to each $\cQ_i$. Either we obtain our strong bramble immediately, or each $\cQ_i$ contains a structured subwalkage $\cQ'_i$ that is cyclic of size $q_i = s'$ or untangled of size $q_i = u'$ (trimming to exact size via Lemma~(lem:untangled-ops)(2)). If $\degen(I(\cW \sqcup \cQ'_i)) \ge D_0 = d_B(t, w)$ for some $i \in [w']$, then Lemma~(lem:bowtie) produces either the desired strong bramble or a closed walkage of size $w$ whose walks each contain a distinct full walk $W_{j_r} \in \cW$ (and hence all of $A_{j_r}^0$), finishing the proof.

Assume therefore that $\degen(I(\cW \sqcup \cQ'_i)) \le D_0 - 1$ for every $i \in [w']$. The bipartite intersection graph $H_i = I((\cW \setminus \{W_i\}) \sqcup \cQ'_i)$ is $(D_0 - 1)$-degenerate on $(w' - 1) + q_i = 2K_0 + q_i > D_0 - 1$ vertices, so $|E(H_i)| < (D_0 - 1)(2K_0 + q_i)$. Let $e_{i \to j}$ count the walks in $\cQ'_i$ intersecting $W_j$ ($j \neq i$), so $\sum_{j \in [w'] \setminus \{i\}} e_{i \to j} = |E(H_i)|$. We choose a subset $S \subseteq [w']$ of size $M_S = 4w - 2$ uniformly at random (valid since $w \ge 2$ and $D_0 \ge 8192$ give $6 \le M_S < 2K_0 + 1 = w'$). Conditioned on $i \in S$, each $j \neq i$ falls in $S$ with probability $(M_S - 1)/(w' - 1) = 1 / (4(D_0 - 1))$, so
\[
\mathbb{E}\!\left[\sum_{j \in S \setminus \{i\}} e_{i \to j} \;\middle|\; i \in S\right] = \frac{|E(H_i)|}{4(D_0 - 1)} < \frac{K_0}{2} + \frac{q_i}{4}.
\]
Call $i \in S$ *good in $S$* if $\sum_{j \in S \setminus \{i\}} e_{i \to j} < K_0 + q_i/2$. By Markov's inequality, $\Pr[i \text{ is good in } S \mid i \in S] > 1/2$, whence the expected number of good indices in $S$ exceeds $M_S / 2 = 2w - 1$. We fix a subset $S$ with at least $2w - 1$ good indices $j_1 < \dots < j_{2w-1}$, and write $W'_a = W_{j_a}$ ($a \in [2w - 1]$). Because $q_{j_a} \in \{2s + 2K_0, 2u + 2K_0\}$ is even, $K_0 + q_{j_a}/2$ is an integer, so $\sum_{b \in [2w-1] \setminus \{a\}} e_{j_a \to j_b} \le K_0 + q_{j_a}/2 - 1$. Deleting from $\cQ'_{j_a}$ every walk intersecting $\bigcup_{b \neq a} V(W'_b)$ leaves a subwalkage $\cQ''_a \subseteq \cQ'_{j_a}$ disjoint from $\bigcup_{b \neq a} V(W'_b)$, of size at least $s + 1$ (if cyclic) or at least $u + 1$ (if untangled, preserving untangledness by Lemma~(lem:untangled-ops)(2)).

We partition $[2w - 1] = Z_c \sqcup Z_u$, putting $a \in Z_c$ whenever $\cQ''_a$ contains a cyclic subwalkage $\cQ^*_a$ of size $s$. For distinct $a, b \in Z_u$, if $\degen(I(\cQ''_a \sqcup \cQ''_b)) \ge d_B(t, s)$, then Lemma~(lem:bowtie) would yield either our strong bramble or a cyclic subwalkage of $\cQ''_a$ of size $s$, contradicting $a \in Z_u$. We choose a subset $Z$ of size $w$ inside whichever of $Z_c, Z_u$ has size at least~$w$.

If $Z \subseteq Z_c$, let $\cZ_a$ be the closed walkage of size $s$ witnessing $\cQ^*_a$. Note that $I(\cQ^*_a \sqcup \cQ^*_b)$ is a subgraph of $I(\cZ_a \sqcup \cZ_b)$, and any closed walk shared by $\cZ_a$ and $\cZ_b$ ($a \neq b$) is adjacent only to its copy in $I(\cZ_a \sqcup \cZ_b)$ (degree $1 < 2 \le d_K(t)$). Thus if $\degen(I(\cQ^*_a \sqcup \cQ^*_b)) \ge d_K(t)$ for some distinct $a, b \in Z$, then $\degen(I(\cZ_a \cup \cZ_b)) \ge d_K(t)$ and Lemma~(lem:dense-bramble) produces our strong bramble. Otherwise Lemma~(lem:ism) on $I(\bigsqcup_{a \in Z} \cQ^*_a)$ selects pairwise vertex-disjoint walks $\{Q_a \in \cQ^*_a : a \in Z\}$. If instead $Z \subseteq Z_u$, then $\degen(I(\cQ''_a \sqcup \cQ''_b)) < d_B(t, s)$ for all distinct $a, b \in Z$, so Lemma~(lem:ism) on $I(\bigsqcup_{a \in Z} \cQ''_a)$ again selects pairwise vertex-disjoint walks $\{Q_a \in \cQ''_a : a \in Z\}$.

Finally, for each $a \in Z$, since $\tau_{j_a}(\en(Q_a)) < \tau_{j_a}(a_{j_a, m+1}) < \dots < \tau_{j_a}(a_{j_a, m+\ell}) < \tau_{j_a}(\st(Q_a))$, concatenating $Q_a$ with the forward subwalk of $W'_a$ from position $\tau_{j_a}(\en(Q_a))$ to $\tau_{j_a}(\st(Q_a))$ gives a closed walk $W''_a$ containing $A_{j_a}^0$. Because $\{W'_a\}_{a \in Z}$ and $\{Q_a\}_{a \in Z}$ are walkages and $Q_a$ avoids $W'_b$ for all $b \neq a$, $\{W''_a : a \in Z\}$ is the required closed walkage.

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
We abbreviate $N = N(w)$, $M = M(w) = N d_K(w)$, $s = s_B(w)$, $D = D_B(w)$, $u = u_B(w)$, and $\ell' = w_S(w, s, 2u)$, so $\ell_E(w) = (N - 1)\ell'$. For each $i \in [N]$, we pick $A_i \subseteq V(W_i) \cap A$ of size $(N - 1)\ell'$ with $\bigcup_{i=1}^N A_i$ well-linked, and partition $A_i = \bigsqcup_{j \in [N] \setminus \{i\}} A_{i,j}$ into $N - 1$ subsets of size $\ell'$. The $2M$ sets $\{A_{i,j} : i \neq j \in [N]\}$ are pairwise disjoint subsets of $A$.

Let $E_0 = \{(i, j) : 1 \le i < j \le N\}$, so $|E_0| = M$. For each pair $e = (i, j) \in E_0$, we fix a linkage $\cL_e$ of size $\ell'$ from $A_{i,j}$ to $A_{j,i}$ and apply Lemma~(lem:structure) with parameters $(w, s, 2u)$. If $\cB_0$ is returned we are done; otherwise $\cL_e$ contains either a cyclic subwalkage of size $s$, witnessed by a closed walkage $\cE_e$ of size $s$ whose walks meet $A$, $V(W_i)$, and $V(W_j)$, or an untangled subwalkage of size $2u$, from which Lemma~(lem:untangled-ops)(3) extracts an untangled walkage $\cU_e$ of size $u$ in which every $U \in \cU_e$ satisfies $\st(U), \en(U) \in A_{i,j} \subseteq V(W_i) \cap A$ and $V(U) \cap A_{j,i} \neq \emptyset$ (hence $V(U) \cap V(W_j) \neq \emptyset$). We partition $E_0 = E_c \sqcup E_u$ accordingly.

While there exist distinct $e, e' \in E_u$ with $\degen(I(\cU_e \sqcup \cU_{e'})) \ge D = d_B(w, s)$, we apply Lemma~(lem:bowtie) to $\cU_e$ and $\cU_{e'}$. Either we obtain $\cB_0$ immediately, or we obtain closed walkages $\cE_e$ and $\cE_{e'}$ of size $s$ whose members contain walks of $\cU_e$ and $\cU_{e'}$ respectively (hence still meet $A$ and both endpoint walks of $e$, resp.\ $e'$), and we transfer $e$ and $e'$ from $E_u$ to $E_c$. This terminates in at most $M/2$ steps.

At termination, $|E_c| + |E_u| = M = N d_K(w)$, so one of the two sets---call it $E_*$---satisfies $|E_*| \ge \frac{1}{2} N d_K(w)$. If $E_* = E_c$, we check whether $\degen(I(\cE_e \sqcup \cE_{e'})) \ge d_K(w)$ for some distinct $e, e' \in E_c$; if so, discarding degree-$1$ shared walks shows $\degen(I(\cE_e \cup \cE_{e'})) \ge d_K(w)$, and Lemma~(lem:dense-bramble) produces $\cB_0$. Otherwise Lemma~(lem:ism) on $I(\bigsqcup_{e \in E_*} \cE_e)$ selects pairwise vertex-disjoint closed walks $\{Z_e \in \cE_e : e \in E_*\}$; rerooting each $Z_e$ ($e = (i, j)$) at a vertex of $V(Z_e) \cap V(W_i)$ gives a closed walk $Y_e$ with $\st(Y_e) = \en(Y_e) \in V(W_i)$ and $V(Y_e) \cap V(W_j) \neq \emptyset$. If instead $E_* = E_u$, then $\degen(I(\cU_e \sqcup \cU_{e'})) < D$ for all distinct $e, e' \in E_u$, so Lemma~(lem:ism) on $I(\bigsqcup_{e \in E_*} \cU_e)$ selects pairwise vertex-disjoint walks $\{Y_e \in \cU_e : e \in E_*\}$, each with $\st(Y_e), \en(Y_e) \in V(W_i)$ and $V(Y_e) \cap V(W_j) \neq \emptyset$ for $e = (i, j)$.

In either case, the undirected graph $H_* = ([N], E_*)$ has average degree $2|E_*|/N \ge d_K(w)$, which is at least $c_0 w \sqrt{\log_2(w+1)}$. By Proposition~(prop:kostochka), $H_*$ contains $K_w$ as a minor: pairwise disjoint non-empty branch sets $S_1, \dots, S_w \subseteq [N]$ such that each $H_*[S_r]$ is connected and there is an edge $e_{r, r'} \in E_*$ joining $S_r$ and $S_{r'}$ for every $1 \le r < r' \le w$. Let $E_1 = (\bigcup_{r=1}^w E(H_*[S_r])) \cup \{e_{r,r'} : 1 \le r < r' \le w\} \subseteq E_*$, and for each $r \in [w]$ define
\[
B_r = \left(\bigcup_{i \in S_r} W_i\right) \cup \left(\bigcup_{\substack{e = (i, j) \in E_1 \\ i \in S_r}} Y_e\right).
\]
Every $B_r$ meets $A$ via $W_{i_0}$ for any $i_0 \in S_r$. Because $S_1, \dots, S_w$ are pairwise disjoint, each $W_i$ belongs to at most one $B_r$, and each $e = (i, j) \in E_1$ ($i < j$) has $i \in S_r$ for at most one $r \in [w]$; since $\{W_i\}_{i=1}^N$ and $\{Y_e\}_{e \in E_*}$ are walkages, $\{B_1, \dots, B_w\}$ has vertex congestion at most~$2$.

To check strong connectivity of $B_r$, observe that each $W_i$ ($i \in S_r$) is strongly connected, and for every internal edge $e = (i, j) \in E(H_*[S_r])$ ($i < j$), the ear $Y_e \subseteq B_r$ starts in $V(W_i)$, visits $V(W_j)$, and ends in $V(W_i)$, mutually linking $W_i$, $W_j$, and $V(Y_e)$. Connectedness of $H_*[S_r]$ makes $(\bigcup_{i \in S_r} W_i) \cup (\bigcup_{e \in E(H_*[S_r])} Y_e)$ strongly connected, and every cross-edge $e = (i, j) \in E_1$ with $i \in S_r$ and $j \notin S_r$ attaches an ear $Y_e$ whose start and end both lie in $V(W_i)$, preserving strong connectivity. Finally, for $1 \le r < r' \le w$, writing $e_{r,r'} = (i, j)$ ($i < j$), one of $\{B_r, B_{r'}\}$ contains $Y_{e_{r,r'}}$ (the bag with $i$) and the other contains $W_j$, so $\emptyset \neq V(Y_{e_{r,r'}}) \cap V(W_j) \subseteq V(B_r) \cap V(B_{r'})$. Thus $\cB_0 = \{B_1, \dots, B_w\}$ is the required strong bramble.

Composing Lemmas~(lem:cws) and~(lem:ear-bramble) along a simple directed path spine now gives the $O(w^{14}(\log_2(w+2))^7)$ bound.

**Theorem.** 
For $w \ge 2$, define
\[
p(w) = w_*\!\big(w,\; N(w)\big) \cdot \ell_*\!\big(w,\; \ell_E(w),\; N(w)\big).
\]
Then $p(w) = O\!\big(w^{14} (\log_2(w + 2))^7\big)$. Whenever $G$ contains a simple directed path $P$ and a well-linked set $A \subseteq V(P)$ of size $p(w)$, $G$ contains a strong bramble $\cB_0$ of size $w$ and vertex congestion at most~$2$ such that $V(B) \cap A \neq \emptyset$ for every $B \in \cB_0$.

**Proof.** 
We order $A = (a_1, \dots, a_{p(w)})$ along $P$, put $\tilde{w} = w_*(w, N(w))$ and $\tilde{\ell} = \ell_*(w, \ell_E(w), N(w))$, partition $A$ into $\tilde{w}$ consecutive blocks of size $\tilde{\ell}$, and let $W_i$ be the subpath of $P$ from the first to the last vertex of the $i$-th block ($i \in [\tilde{w}]$). Threaded by the intervening subpaths of $P$, $\{W_1, \dots, W_{\tilde{w}}\}$ is an untangled walkage satisfying Lemma~(lem:cws) with parameters $(w, \ell_E(w), N(w))$. Lemma~(lem:cws) returns either $\cB_0$ directly or a closed walkage of size $N(w)$ that is $\ell_E(w)$-linked inside $A$, from which Lemma~(lem:ear-bramble) yields $\cB_0$.

To verify the asymptotic order, write $d = d_K(w) = \Theta(w (\log_2(w+2))^{1/2})$. Tracing Lemma~(lem:ear-bramble) gives $N(w) = \Theta(d)$, $M(w) = \Theta(d^2)$, $s_B(w) = \Theta(d^3)$, $D_B(w) = \Theta(d^4)$, $u_B(w) = \Theta(d^6)$, $w_S(w, s_B(w), 2 u_B(w)) = \Theta(s_B(w) \, d \, u_B(w)) = \Theta(d^{10})$, and $\ell_E(w) = \Theta(d^{11})$. Inside Lemma~(lem:cws) at $(w, \ell_E(w), N(w))$, we have $s = \Theta(d^2)$, $u = \Theta(d^4)$, $D_0 = \Theta(d^2)$, $K_0 = \Theta(d^3)$, $s' = \Theta(d^3)$, $u' = \Theta(d^4)$, and $w_S(w, s', u') = \Theta(s' \, d \, u') = \Theta(d^8)$, so $\tilde{\ell} = \Theta(d^{11} + d^8) = \Theta(d^{11})$ and $\tilde{w} = 2K_0 + 1 = \Theta(d^3)$. Hence $p(w) = \tilde{w} \tilde{\ell} = \Theta(d^{14}) = \Theta(w^{14}(\log_2(w+2))^7)$.

## Extracting a Bipartite Sub-Bramble Linked to $T$

If a strong bramble of size $78k$ and congestion~$2$ fails to yield $k$ half-integral odd cycles through disjoint odd triples of bags, then the remaining $72k$ bags must agree in parity globally: their union is bipartite while retaining enough vertices of $A$ to stay tethered to the unique giant non-bipartite component after any deletion of fewer than $18k$ vertices.

**Lemma.** 
Let $k \ge 2$, and suppose $G$ satisfies $(\star_k)$ with $s(k) \ge 2 p(78k)^2$. Let $(P, A)$ be the spine given by Lemma~(lem:spine) for $p = p(78k)$, and let $\cB_0$ be the congestion-$2$ strong bramble of size $78k$ given by Theorem~(thm:spine-to-bramble) (with $V(B) \cap A \neq \emptyset$ for all $B \in \cB_0$). Then either $\nu_2(G) \ge k$, or there exists $\cB \subseteq \cB_0$ of size $|\cB| = 72k$ such that the subgraph union $U = \bigcup_{B \in \cB} B$ (with $V(U) = \bigcup_{B \in \cB} V(B)$ and $E(U) = \bigcup_{B \in \cB} E(B)$, not necessarily induced in $G$) is bipartite, and $\cB$ obeys property $(\dagger_{18k})$: for every $Y \subseteq V(G)$ with $|Y| < 18k$, every bag $B \in \cB$ disjoint from $Y$ lies inside the unique non-bipartite strong component $C_Y$ of $G - Y$.

**Proof.** 
We greedily extract pairwise disjoint triples $\{B_{a_i}, B_{b_i}, B_{c_i}\} \subseteq \cB_0$ whose subgraph union contains a simple directed odd cycle $O_i$, until no such triple remains. If we extract at least $2k - 1$ triples, then $O_1, \dots, O_{2k-1}$ inherit vertex congestion at most~$2$ from $\cB_0$, so Remark~(rem:conventions) yields at least $\lceil (2k - 1)/2 \rceil = k$ cycles with pairwise distinct vertex sets, giving $\nu_2(G) \ge k$.

Otherwise at most $2k - 2$ triples ($6k - 6$ bags) are removed, leaving at least $72k + 6$ bags. We pick any subset $\cB$ of size $72k$ among them, so no triple of bags in $\cB$ contains a directed odd cycle in its subgraph union. Fixing a base bag $B_0 \in \cB$ and a proper $2$-coloring $c_0 \colon V(B_0) \to \{0, 1\}$, we observe that for every $B \in \cB$, the union $B_0 \cup B$ is strongly connected and odd-cycle-free and hence admits a unique proper $2$-coloring $c_B$ extending $c_0$. For any $B, B' \in \cB$, the triple union $B_0 \cup B \cup B'$ is likewise strongly connected and odd-cycle-free, so its unique proper $2$-coloring extending $c_0$ must agree with both $c_B$ and $c_{B'}$. Thus $c_B$ and $c_{B'}$ coincide on $V(B) \cap V(B')$, gluing into a global proper $2$-coloring $c \colon V(U) \to \{0, 1\}$ of $U$.

To check $(\dagger_{18k})$, we fix $Y \subseteq V(G)$ with $|Y| \le 18k - 1 < s(k)$, and set $\cB_Y = \{B \in \cB : V(B) \cap Y = \emptyset\}$ and $U_Y = \bigcup_{B \in \cB_Y} B$. Since $\cB$ has congestion at most~$2$, we have $|\cB_Y| \ge 72k - 2|Y| \ge 36k + 2$, so $U_Y$ is strongly connected in $G - Y$. Because every bag in $\cB_Y$ meets $A$ and each vertex of $A$ lies in at most two bags, $|A \cap V(U_Y)| \ge \lceil |\cB_Y|/2 \rceil \ge 18k + 1 > |Y|$. By $(\star_k)$, $Z = T \cap V(C_Y)$ has $|Z| > |T|/2$. Restricting the order-$p$ linkages between $A$ and $Z$ from Lemma~(lem:spine) to $A \cap V(U_Y)$ produces more than $|Y|$ pairwise vertex-disjoint paths in each direction between $V(U_Y)$ and $V(C_Y)$ in $G$, so at least one path in each direction avoids $Y$. Strong connectivity of $U_Y$ and maximality of the strong component $C_Y$ in $G - Y$ force $U_Y \subseteq C_Y$.

## Two-Phase Menger and Directional Arc Pruning in $G \times \Ktwo$

We now close the proof inside the bipartite double cover $D = G \times \Ktwo$. A naive single Menger call between $U^+$ and $U^-$ can suffer congestion~$3$: a lifted path might visit a vertex $v$ on both layers while a closing walk in $U$ visits $v$ a third time. Our two-phase construction blocks this collision cleanly. Phase~1 extracts $18k$ disjoint odd-lift bridges $\cP$; bramble-minimal shortening clears their interiors from the $36k$ remaining bags $\cB_r$; two directional arc-pruning rules sever arcs entering unshielded vertices of $\cB_r^+$ or leaving unshielded vertices of $\cB_r^-$ while keeping every Phase~1 bridge intact; and Phase~2 Menger then extracts $6k$ paths whose $2k$ endpoint-disjoint closures in $U$ have exact congestion at most~$2$ (Figure~(fig:two-phase)).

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
\caption{Two-phase Menger and directional arc pruning in $D = G \times \Ktwo$. After $\cB$-minimal shortening, the $18k$ Phase~1 paths $\cP$ and the lifts $\cB_s^+$, $\cB_e^-$ survive Rules~1 and~2 in $D'$, certifying a Phase~2 linkage $\cQ$ of $6k$ paths from $R^+$ to $R^-$ whose closing walks in $U$ have congestion at most~$2$.}
\end{figure}

**Theorem.** 
Let $k \ge 1$ be an integer. Suppose $G$ contains a strong bramble $\cB$ of size $72k$ and vertex congestion at most~$2$ such that $U = \bigcup_{B \in \cB} B$ admits a proper $2$-coloring $c \colon V(U) \to \{0, 1\}$ and $\cB$ satisfies $(\dagger_{18k})$: for every $Y \subseteq V(G)$ with $|Y| < 18k$, all bags of $\cB$ disjoint from $Y$ lie in a single non-bipartite strong component of $G - Y$. Then $G$ contains $2k$ closed directed odd walks of vertex congestion at most~$2$, and hence $\nu_2(G) \ge k$.

**Proof.** 
We work in the bipartite double cover $D = G \times \Ktwo$ with projection $\pi(v, i) = v$. For each bag $B \in \cB$, define its two lifts $B^+ = \{(v, c(v)) : v \in V(B)\}$ and $B^- = \{(v, 1 - c(v)) : v \in V(B)\}$, and set $U^+ = \bigcup_{B \in \cB} B^+$ and $U^- = \bigcup_{B \in \cB} B^-$. Note that $U^+ \cap U^- = \emptyset$; that $D[B^+]$ and $D[B^-]$ are strongly connected for every $B \in \cB$ (every arc of $B \subseteq U$ flips $c$ and thus lifts inside $D[B^+]$ and $D[B^-]$); and that for any $B_1, B_2 \in \cB$, a shared vertex $v \in V(B_1) \cap V(B_2)$ yields $(v, c(v)) \in B_1^+ \cap B_2^+$ and $(v, 1 - c(v)) \in B_1^- \cap B_2^-$.

For a spanning subgraph $H \subseteq D$ and subsets $\cX, \cY \subseteq \cB$, we form the auxiliary digraph $\cM(H; \cX^+, \cY^-)$ by adjoining to $H$ a source $a_B$ with arcs to all vertices of $B^+$ ($B \in \cX$) and a sink $b_B$ with arcs from all vertices of $B^-$ ($B \in \cY$); we write $S_{\cX} = \{a_B : B \in \cX\}$ and $T_{\cY} = \{b_B : B \in \cY\}$.

We split $\cB = \cB_A \sqcup \cB_B$ with $|\cB_A| = |\cB_B| = 36k$ and check that $\cM(D; \cB_A^+, \cB_B^-)$ has no $(S_{\cB_A}, T_{\cB_B})$-separator of size at most $18k - 1$. Let $W = \{a_B : B \in \cB_1\} \cup \{b_B : B \in \cB_2\} \cup X$ ($\cB_1 \subseteq \cB_A$, $\cB_2 \subseteq \cB_B$, $X \subseteq V(D)$) satisfy $|\cB_1| + |\cB_2| + |X| \le 18k - 1$. Then $Y = \pi(X)$ has $|Y| \le |X| \le 18k - 1$ and meets at most $2|X|$ bags of $\cB$. Since $|\cB_1| + 2|X| \le 2(18k - 1) = 36k - 2 < 36k$ and symmetrically $|\cB_2| + 2|X| < 36k$, we can choose bags $B_a \in \cB_A \setminus \cB_1$ and $B_b \in \cB_B \setminus \cB_2$ both disjoint from $Y$. By $(\dagger_{18k})$, $B_a$ and $B_b$ lie in a single non-bipartite strong component $C_Y$ of $G - Y$, so $C_Y \times \Ktwo \subseteq D - X$ is strongly connected and contains a directed path from $B_a^+$ to $B_b^-$ avoiding $W$. By Menger's theorem, stripping the auxiliary sources and sinks gives $18k$ pairwise vertex-disjoint paths $\cP = \{P_1, \dots, P_{18k}\}$ in $D$ and injective maps $h^+ \colon \cP \to \cB_A$, $h^- \colon \cP \to \cB_B$ with $\st(P) \in h^+(P)^+$ and $\en(P) \in h^-(P)^-$; every $P \in \cP$ has length at least~$1$ since $U^+ \cap U^- = \emptyset$.

Next we carry out $\cB$-minimal shortening. Maintain a family $\cP$ of $18k$ pairwise vertex-disjoint paths in $D$ and injective maps $h^+, h^- \colon \cP \to \cB$ with disjoint images $\cB_s = h^+(\cP)$ and $\cB_e = h^-(\cP)$, writing $\cB_r = \cB \setminus (\cB_s \cup \cB_e)$ ($|\cB_r| = 36k$). Whenever some $P \in \cP$ has an internal vertex $x \in V(P) \setminus \{\st(P), \en(P)\}$ lying in $B^+$ (respectively $B^-$) for some $B \in \cB_r$, we replace $P$ by its suffix $P[x \to \en(P)]$ and update $h^+(P) \leftarrow B$ (respectively its prefix $P[\st(P) \to x]$ and $h^-(P) \leftarrow B$). Each update preserves vertex-disjointness of $\cP$ as well as injectivity and disjointness of $h^+, h^-$, while strictly decreasing $\sum_{P \in \cP} |E(P)|$. At termination, no internal vertex of any $P \in \cP$ belongs to $\bigcup_{B \in \cB_r} (B^+ \cup B^-)$.

Set $S^+ = \bigcup_{B \in \cB_s} B^+$, $E^- = \bigcup_{B \in \cB_e} B^-$, $R^+ = \bigcup_{B \in \cB_r} B^+$, and $R^- = \bigcup_{B \in \cB_r} B^-$. We define the spanning subgraph $D' \subseteq D$ by deleting every arc $(u, v) \in E(D)$ with $v \in R^+ \setminus S^+$ (Rule~1) and every arc $(u, v) \in E(D)$ with $u \in R^- \setminus E^-$ (Rule~2).

We check that every arc of $D[B^+]$ ($B \in \cB_s$), every arc of $D[B^-]$ ($B \in \cB_e$), and every arc of every $P \in \cP$ survives in $D'$. Indeed, an arc $(u, v)$ of $D[B^+]$ ($B \in \cB_s$) has $v \in S^+$ (escaping Rule~1) and $u \in U^+$ (disjoint from $R^- \subseteq U^-$, escaping Rule~2); symmetrically, every arc of $D[B^-]$ ($B \in \cB_e$) survives. For an arc $(u, v)$ of $P \in \cP$, the head $v \neq \st(P)$ is either internal to $P$ (so $v \notin R^+$ by $\cB$-minimality) or equals $\en(P) \in U^-$ (disjoint from $R^+ \subseteq U^+$), escaping Rule~1; symmetrically, $u \neq \en(P)$ is either internal ($u \notin R^-$) or equals $\st(P) \in U^+$ (disjoint from $R^-$), escaping Rule~2.

Now consider the Phase~2 Menger digraph $\cM(D'; \cB_r^+, \cB_r^-)$. Suppose for contradiction that a separator $W' = \{a_B : B \in \cB'_1\} \cup \{b_B : B \in \cB'_2\} \cup X'$ ($\cB'_1, \cB'_2 \subseteq \cB_r$, $X' \subseteq V(D')$) separates $S_{\cB_r}$ from $T_{\cB_r}$ with $|\cB'_1| + |\cB'_2| + |X'| \le 6k - 1$. Each vertex $x \in X'$ lies on at most one path of $\cP$, and (since $U^+ \cap U^- = \emptyset$ and $\cB$ has congestion at most~$2$) belongs to at most two sets among $\{B^+ : B \in \cB_s\} \sqcup \{B^- : B \in \cB_e\}$. Hence $X'$ meets $V(P) \cup h^+(P)^+ \cup h^-(P)^-$ for at most $3|X'| \le 18k - 3 < 18k$ paths $P \in \cP$; we fix a path $P \in \cP$ with $X' \cap (V(P) \cup h^+(P)^+ \cup h^-(P)^-) = \emptyset$. Likewise $|\cB'_1| + |\cB'_2| + 2|\pi(X')| \le 2(|\cB'_1| + |\cB'_2| + |X'|) \le 12k - 2 < 36k = |\cB_r|$, so we pick a bag $B^* \in \cB_r \setminus (\cB'_1 \cup \cB'_2)$ with $V(B^*) \cap \pi(X') = \emptyset$. Picking $x_0 \in B^{*+} \cap h^+(P)^+$ and $y_0 \in h^-(P)^- \cap B^{*-}$ (both outside $X'$), the survival of $D[h^+(P)^+]$, $P$, and $D[h^-(P)^-]$ in $D'$ yields a directed walk $x_0 \leadsto \st(P) \leadsto \en(P) \leadsto y_0$ in $D' - X'$, contradicting that $W'$ separates $a_{B^*}$ from $b_{B^*}$.

By Menger's theorem, stripping auxiliary sources and sinks yields $6k$ pairwise vertex-disjoint directed paths $\cQ = \{Q_1, \dots, Q_{6k}\}$ in $D'$ and injective maps $g^+, g^- \colon \cQ \to \cB_r$ with $\st(Q) \in g^+(Q)^+$ and $\en(Q) \in g^-(Q)^-$. In the conflict graph on $\cQ$ joining distinct $Q, Q'$ whenever $\{g^+(Q), g^-(Q)\} \cap \{g^+(Q'), g^-(Q')\} \neq \emptyset$, injectivity of $g^+$ and $g^-$ bounds the maximum degree by~$2$ (at most one $Q'$ with $g^-(Q') = g^+(Q)$ and at most one $Q''$ with $g^+(Q'') = g^-(Q)$). Greedy selection therefore picks $2k$ paths---relabeled $Q_1, \dots, Q_{2k}$---whose endpoint bag-sets $\{A_i, C_i\} = \{g^+(Q_i), g^-(Q_i)\}$ ($A_i = C_i$ permitted) are pairwise disjoint subsets of $\cB_r$.

For each $i \in [2k]$, write $\st(Q_i) = (u_i, c(u_i)) \in A_i^+$ and $\en(Q_i) = (v_i, 1 - c(v_i)) \in C_i^-$. Since $C_i \cup A_i \subseteq U$ is a strongly connected subgraph of $U$, we pick a directed path $Z_i^*$ in $C_i \cup A_i$ from $v_i$ to $u_i$ (of length $0$ if $v_i = u_i$) and form the closed directed walk $W_i = \pi(Q_i) \cdot Z_i^*$. Because $Q_i$ walks from $(u_i, c(u_i))$ to $(v_i, 1 - c(v_i))$ in $G \times \Ktwo$ while $Z_i^*$ walks from $v_i$ to $u_i$ in the $2$-colored digraph $U$, we have $|\pi(Q_i)| \equiv c(u_i) + c(v_i) + 1 \pmod 2$ and $|Z_i^*| \equiv c(u_i) + c(v_i) \pmod 2$, so $|W_i|$ is odd. We pick a simple directed odd cycle $O_i \subseteq W_i$.

It remains to verify that $\{W_1, \dots, W_{2k}\}$ has vertex congestion at most~$2$. Fix $v \in V(G)$. If $v \notin V(U)$, then $v \notin V(Z_i^*)$ for all $i$, and only $(v, 0)$ and $(v, 1)$ can appear across the pairwise vertex-disjoint paths $Q_1, \dots, Q_{2k}$, so $v$ belongs to at most two walks $W_i$. If $v \in V(U)$, write $v^+ = (v, c(v))$ and $v^- = (v, 1 - c(v))$, and let $n_s, n_e, n_r$ count the bags containing $v$ in $\cB_s, \cB_e, \cB_r$ respectively, so $n_s + n_e + n_r \le 2$. Any index $i \in [2k]$ with $v \in V(W_i)$ must satisfy at least one of three conditions: first, $v \in V(C_i \cup A_i)$ (which covers $v \in V(Z_i^*)$, $v^+ = \st(Q_i)$, and $v^- = \en(Q_i)$), occurring for at most $n_r$ indices because $\{A_i, C_i\}_{i=1}^{2k}$ are pairwise disjoint inside $\cB_r$; second, $v^+ \in V(Q_i) \setminus \{\st(Q_i)\}$ (so $Q_i$ enters $v^+$ along an arc of $D'$), occurring for at most one index by disjointness of $\cQ$ and for $0$ indices whenever $n_r \ge 1$ and $n_s = 0$ (as then $v^+ \in R^+ \setminus S^+$ has in-degree $0$ in $D'$ by Rule~1), hence at most $\ind{n_r = 0 \lor n_s \ge 1}$ indices; or third, $v^- \in V(Q_i) \setminus \{\en(Q_i)\}$ (so $Q_i$ leaves $v^-$ in $D'$), symmetrically bounded by $\ind{n_r = 0 \lor n_e \ge 1}$ indices by Rule~2.

Summing these three bounds across $n_s + n_e + n_r \le 2$, the total congestion of $v$ is at most
\[
n_r + \ind{n_r = 0 \lor n_s \ge 1} + \ind{n_r = 0 \lor n_e \ge 1},
\]
which is at most $0 + 1 + 1 = 2$ when $n_r = 0$, at most $1 + 1 = 2$ when $n_r = 1$ (since $n_s + n_e \le 1$ forces at least one of $n_s, n_e$ to vanish), and $2 + 0 + 0 = 2$ when $n_r = 2$ (where $n_s = n_e = 0$).

Hence $\{O_1, \dots, O_{2k}\}$ has vertex congestion at most~$2$. By Remark~(rem:conventions), at least $\lceil 2k / 2 \rceil = k$ of these simple directed odd cycles have pairwise distinct vertex sets, giving $\nu_2(G) \ge k$.

**Proof (Proof of Theorem~(thm:main)).** 
By Theorem~(thm:spine-to-bramble), $p(78k) = O(k^{14}(\log_2(k + 2))^7)$, so $2 p(78k)^2 = O(k^{28}(\log_2(k + 2))^{14})$. We fix an absolute constant $C_0 \ge 1$ (explicit in $c_0$) such that setting $s(k) = C_0 k^{28} (\log_2(k + 2))^{14}$ gives $2 p(78k)^2 \le s(k)$ for every integer $k \ge 2$. We put $L(k) = (\log_2(k + 2))^{14}$ (non-decreasing on $\N^+$ with $L(k) \ge (\log_2 3)^{14} > 1$), $F(1) = 0$, $F(k) = 3 C_0 k^{29} (\log_2(k + 2))^{14}$ for $k \ge 2$, and $C = 3 C_0$.

For any $k \ge 2$ and any digraph $G$ satisfying $(\star_k)$, Lemma~(lem:spine) gives a simple directed path $P$ and a well-linked set $A \subseteq V(P)$ of size $p(78k)$ linked to every $Z \subseteq T$ of size at least $|T|/2$; Theorem~(thm:spine-to-bramble) extracts a congestion-$2$ strong bramble $\cB_0$ of size $78k$ whose bags all meet $A$; and Lemma~(lem:bip-bramble) combined with Theorem~(thm:two-phase) yields $\nu_2(G) \ge k$. Lemma~(lem:superadditive) therefore shows that every finite digraph $G$ and positive integer $k$ satisfy either $\nu_2(G) \ge k$ or $\tau(G) \le F(k)$.

Finally, using $\ln t \le t / e$ for $t > 0$ and $k + 2 \le 3k$ for $k \ge 1$, we obtain
\[
\ln(k + 2) = 14 \ln\!\big((k + 2)^{1/14}\big) \le \frac{14}{e}(k + 2)^{1/14} \le \frac{14}{e}(3k)^{1/14},
\]
so $(\log_2(k + 2))^{14} \le 3 \bigl(\frac{14}{e \ln 2}\bigr)^{14} k$. Thus $F(k) \le f(k) = 3 C \bigl(\frac{14}{e \ln 2}\bigr)^{14} k^{30}$ for all $k \ge 1$.

## Verification and Acknowledgments

The language model Gemini 4 Neon did the heavy lifting on both the proof and the prose; the author claims no mastery of the subject. A computer-checked Lean proof of the main result is archived at <https://doi.org/10.5281/zenodo.25043301>.

## References

- **[CamposLNS2026]** V.~A. Campos, R.~Lopes, R.~Nogueira, and I.~Sau,
*Polynomial directed treewidth forces a large bramble with congestion two*,
preprint, arXiv:2610.13270, 2026.

- **[ChuzhoyTan2021]** J.~Chuzhoy and Z.~Tan,
*Towards tight(er) bounds for the excluded grid theorem*,
J.\ Combin.\ Theory Ser.\ B **146** (2021), 219--265.

- **[ErdosLovasz1975]** P.~Erd\H{o}s and L.~Lov\'asz,
*Problems and results on $3$-chromatic hypergraphs and some related questions*,
in: Infinite and Finite Sets, Vol.~II (Keszthely, 1973),
Colloq.\ Math.\ Soc.\ J\'anos Bolyai **10**, North-Holland, Amsterdam, 1975, pp.~609--627.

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
Combinatorica **4** (1984), no.~4, 307--316.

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
Combinatorica **19** (1999), no.~2, 267--296.

- **[ReedRST1996]** B.~Reed, N.~Robertson, P.~Seymour, and R.~Thomas,
*Packing directed circuits*,
Combinatorica **16** (1996), no.~4, 535--554.

- **[ReedWood2012]** B.~A. Reed and D.~R. Wood,
*Polynomial treewidth forces a large grid-like-minor*,
European J.\ Combin.\ **33** (2012), no.~3, 374--379; arXiv:0809.0724.

- **[Thomason1984]** A.~Thomason,
*An extremal function for contractions of graphs*,
Math.\ Proc.\ Cambridge Philos.\ Soc.\ **95** (1984), no.~2, 261--265.

- **[Thomassen1988]** C.~Thomassen,
*On the presence of disjoint subgraphs of a specified type*,
J.\ Graph Theory **12** (1988), no.~1, 101--111.
