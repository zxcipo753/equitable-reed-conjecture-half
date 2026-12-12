# Equitable coloring at the local Reed midpoint for sufficiently large orders

[Qian Peng](https://orcid.org/0009-0009-2486-2485) and [Peiwei Wu](https://orcid.org/0009-0008-3096-1669)  
Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

[Preprint](main.pdf) · [LaTeX source](main.tex) · [Finite checks](verify_equitable_reed.py) · [Citation](CITATION.cff)

An equitable prescription fixes which of the $k$ labeled classes have size $\lfloor n/k\rfloor$ and which have size $\lceil n/k\rceil$. Let $\omega_x$ be the largest order of a clique containing $x$, and put

$$
D=\max(2,\Delta+1),\qquad \ell=\lceil\log_2 D\rceil,\qquad
K=\max_x\left\lceil\frac{d(x)+1+\omega_x}{2}\right\rceil.
$$

## Results

**Theorem 1.** Every equitable prescription is realizable by a proper coloring if $k\ge K+2^{38}\lceil D^{2/3}\rceil$ and $n\ge N_{\mathrm e}$. For $n\ge N_{\mathrm a}$ there is a uniform deterministic polynomial-time construction given the graph, $k$, and the quotas, without a clique oracle. The explicit sufficient orders are very large.

$$
s=2^{20}\lceil D^{2/3}\rceil,\quad h_0=2^{31}\lceil D\ell^3/s\rceil,\quad
R=2^{20h_0},\quad N_{\mathrm e}=D^{4R},\quad N_{\mathrm a}=2^{N_{\mathrm e}}.
$$

The global bound follows by replacing $K$ with $\lceil(\Delta+1+\omega)/2\rceil$. Disjoint copies of the five-cycle with each vertex replaced by a clique show that the leading saving of half the gap to $\omega$ is sharp.

**Lemma 5 and Theorem 6.** For maximum component order $B$, an ordinary $(k-2t)$-coloring can be converted deterministically in polynomial time when $t\ge1$, $k\ge2t+1$, and $n\ge128k(\lceil k/t\rceil-1)\lceil B/t\rceil$. With $t=2^{20}\lceil\sqrt{D\ell^3}\rceil$, that order condition and $k\ge K+2^{18}t$ suffice for existence. Construction without the ordinary coloring is proved under the additional bound $n\ge D^{D^{20}}$.

**Proposition 4.** A short self-contained construction shows that for $k\ge\max(1,2\Delta)$, lists of size at least $k$ admit a deterministic polynomial-time strongly equitable coloring at every order (each name is used at most $Q=\lceil n/k\rceil$ times and at most $n-(Q-1)k$ names reach $Q$). The midpoint theorem lifts to lists and correspondence systems admitting a map onto $[k]$ that is surjective on every vertex's list, constant on occurrences of each global name, and assigns equal images to every forbidden pair.

**Obstructions.** Sections 8–10 give the exact test for $k<n\le2k$, cut and template criteria, and a finite search for the last failing order. For odd $k\ge3$, the graph $K_{u,u}$ with one isolate and $u=(3k-1)/2$ fails at $n=2\Delta+1$ with quota three. A separate connected family has feasible quotas and a one-hole state that unique-neighbor shifts and full-class jumps cannot complete.

## Reproduction

Run from the repository directory with Python 3.9 or later and Tectonic. The Python program uses only the standard library.

```sh
OMP_NUM_THREADS=1 python3 -W error -I -B verify_equitable_reed.py
OMP_NUM_THREADS=1 python3 -O -W error -I -B verify_equitable_reed.py
tectonic main.tex
```

Both Python runs should end with `PASS` and report 39 named negative checks passed (rejected). The checks use exact integers and rational numbers for finite parameter grids, small graph partitions, exchange and flow tests, shift histories, list transfers, and 24 component conversions (including boundary cases at $k=2t+1$ and exact-threshold order). They include all labeled graphs through five vertices and the two reachable-state searches at $k=4$, $q=3,4$.

The manuscript proves the uniform bounds and running times analytically. The program checks finite instances only. It does not implement the full large-order construction, and no formal proof assistant is used.
