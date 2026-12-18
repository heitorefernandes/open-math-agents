# Certified Enclosure for the Honeycomb Monomer–Dimer Entropy $h_{\mathrm{hc}}$

This contribution certifies the rigorous 21-decimal-place enclosure
$$0.581700366379569565839 \le h_{\mathrm{hc}} \le 0.581700366379569565963$$
(width $1.24 \times 10^{-19}$), tightening the published rigorous bound $[0.58170036482,\, 0.58170036794]$ of Abért–Csikvári–Hubai (2015, arXiv:1405.6740) by more than 10 orders of magnitude (a factor of $2.5 \times 10^{10}$) and extending the 15-digit tensor-network estimate of Li–Liu–Wang (2026, arXiv:2609.07899).

## 1. Lattice and Transfer Matrices

Let $T(2r, 2k)$ be the periodic brick-wall honeycomb torus on $\mathbb{Z}_{2r} \times \mathbb{Z}_{2k}$ ($4rk$ vertices), with horizontal edges $(i, j)\text{--}(i, j+1 \bmod 2k)$ for all $(i,j)$ and vertical edges $(i, j)\text{--}(i+1 \bmod 2r, j)$ whenever $i+j$ is even. Because $2r$ and $2k$ are even, $T(2r, 2k)$ is a 3-regular bipartite graph. Let $Z(2r, 2k)$ denote its total number of matchings (empty matching included).

- **Vertical (2-row) transfer matrix $T_k$ ($2^k$ states)**: Across a horizontal cut between row $2a-1$ and row $2a$, only $k$ vertical edges cross (at odd $j$). Let $A_k \in \mathbb{Z}_{>0}^{2^k \times 2^k}$ be the single-row transfer matrix whose entry $(A_k)_{\alpha,\beta}$ counts horizontal matchings on $C_{2k}$ given occupied odd sites $\alpha$ and occupied even sites $\beta$. Row $2a+1$ swaps even and odd vertical bonds, giving $A_k^T$. Thus
  $$T_k = A_k A_k^T \succeq 0, \qquad Z(2r, 2k) = \operatorname{Tr}(T_k^r).$$
  Reversing the $2k$-cycle ($j \mapsto 2k-1-j$) swaps even site $2t$ with odd site $2(k-1-t)+1$, so $A_k^T = P_k A_k P_k$ where $P_k$ is bit-reversal ($P_k^2 = I$). Hence $B_k := P_k A_k$ is real symmetric with all entries $\ge 1$, $T_k = P_k B_k^2 P_k$, and $\rho(T_k) = \rho(B_k)^2$.

- **Horizontal (2-column) transfer matrix $M_{2r}$ ($4^r$ states)**: Slicing $T(2r, 2k)$ vertically into $k$ identical 2-column layers gives $Z(2r, 2k) = \operatorname{Tr}(M_{2r}^k)$ with $M_{2r} = U_r V_r$, where $U_r = E^{\otimes r}$ is the Kronecker power of the $4\times 4$ single-vertical-edge column matrix $E$ and $V_r = \Sigma_r^{-1} U_r \Sigma_r$ is its 1-bit cyclic shift. Because $(U_r)_{\alpha,0} \ge 1$ and $(V_r)_{0,\gamma} \ge 1$, every entry of $M_{2r}$ is at least $1$ (strictly positive).

The equivalence of the factored $O(k \cdot 2^k)$ action of $B_k$ and the factored $O(r \cdot 4^r)$ action of $M_{2r}$ is cross-checked inside `run.py` (`self_test()`) by verifying $\operatorname{Tr}(M_{2r}^k) = \operatorname{Tr}(B_k^{2r})$ exactly for $(r,k) \in \{(1,2), (2,2), (2,3)\}$.

## 2. Rigorous Lower and Upper Bounds

1. **Lower bound** ($r = 10, 11$): For fixed $k$, $T_k = A_k A_k^T$ is real symmetric positive semidefinite with eigenvalues $\lambda_i \ge 0$, so $Z(2r, 2k) = \sum_i \lambda_i^r$ is log-convex in $r \ge 1$ by Hölder's inequality. Therefore, for every $r, k \ge 1$,
   $$\ln Z(2(r+1), 2k) - \ln Z(2r, 2k) \le \lim_{R\to\infty} \frac{\ln Z(2R, 2k)}{R} = \ln \rho(T_k).$$
   Dividing by $4k$ and letting $k \to \infty$ (using Perron–Frobenius for the strictly positive matrix $M_{2r}$ so $\frac{1}{k}\ln Z(2r, 2k) \to \ln \rho(M_{2r})$, and $\frac{1}{4k}\ln\rho(T_k) \to h_{\mathrm{hc}}$) yields
   $$h_{\mathrm{hc}} \ge \frac{\ln \rho(M_{2(r+1)}) - \ln \rho(M_{2r})}{4}.$$
   We evaluate this at $r = 10$ ($M_{20}, M_{22}$).

2. **Upper bound** ($k = 20$): For every $r, k, q \ge 1$, the bipartite torus $T(2r, 2kq)$ is a $q$-fold graph cover of the bipartite graph $T(2r, 2k)$ via $(i,j) \mapsto (i, j \bmod 2k)$. By the graph-cover submultiplicativity theorem for monomer–dimer partition functions of bipartite graphs (Ruozzi 2012, *The Bethe Partition Function of Log-supermodular Graphical Models*, Theorem 1; Csikvári 2016, *Lower matching conjecture, and a new proof of Schrijver's and Gurvits's theorems*, Theorem 4.1),
   $$Z(2r, 2kq) \le Z(2r, 2k)^q.$$
   Taking $\frac{1}{4rkq}\ln(\cdot)$, letting $r \to \infty$ (using $\rho(T_k) = \rho(B_k)^2$), and then letting $q \to \infty$ (where free and periodic boundary conditions share the thermodynamic limit $h_{\mathrm{hc}}$ because $H(2r, 2kq) \subseteq T(2r, 2kq)$ and boundary edges contribute $O(r + kq)$ to $\ln Z$) yields
   $$h_{\mathrm{hc}} \le \frac{\ln \rho(B_k)}{2k}.$$
   We evaluate this at $k = 20$ ($2k = 40$, $2^{20} = 1{,}048{,}576$ states).

## 3. Exact Arithmetic and Error Analysis

No floating-point number is trusted in the proof:
- Floating-point power iteration is used only to propose a candidate strictly positive integer vector $v > 0$, which is then polished by exact 4-limb integer power iteration in base $2^{24}$.
- **Overflow safety**: Each `int64` limb holds values in $[0, 2^{24}-1]$ before multiplication. One application of $U_{11}$ multiplies entries by at most $5^{11} < 4.9 \times 10^7$, so intermediate limbs stay below $2^{24} \cdot 5^{11} < 8.2 \times 10^{14} \ll 2^{60}$; `apply_A_limbs` normalizes carries every 7 sweeps ($2^{24}\cdot 5^7 < 1.32 \times 10^{12} \ll 2^{60}$). Every normalization explicitly asserts `0 <= limb < 2**60`.
- **Exact Collatz–Wielandt verification**: Because $M_{20}, M_{22}, B_{20}$ are strictly positive, for any strictly positive integer vector $v$ and $w = M v$, $\min_i (w_i / v_i) \le \rho(M) \le \max_i (w_i / v_i)$. `exact_cw_bounds` verifies `lo_num * v_i <= lo_den * w_i` and `hi_den * w_i <= hi_num * v_i` across **every** index $i$ in exact multi-limb integer arithmetic.
- **Exact rational logarithms & outward rounding**: `exact_ln_bounds` reduces $q = 2^m r$ with $r \in [2/3, 4/3]$ ($|z| = |(r-1)/(r+1)| \le 1/5$), sums 35 terms of the $\operatorname{artanh}$ series in exact `fractions.Fraction`, and adds the rigorous geometric remainder bound $2|z|^{71}/(71(1-z^2)) < 10^{-51}$. Final decimal endpoints are rounded strictly outward using exact integer floor/ceiling arithmetic.
