# JSP-000985 / Erdős Problem #1180 — Clean-Room Lean 4 Formalization

A clean-room, self-contained Lean 4 + Mathlib (`v4.33.1`) formalization of **Erdős Problem #1180** (**JSP-000985** in The Justin Sun Prize problem bank):

> Let $\varepsilon > 0$. Does there exist a constant $C_\varepsilon$ such that, for all primes $p$, every residue modulo $p$ is the sum of at most $C_\varepsilon$ many elements of
> $$\{ n^{-1} \bmod p : 1 \le n \le p^\varepsilon,\; \gcd(n, p) = 1 \}?$$

## Mathematical Attribution

- **Problem posed:** P. Erdős and R. L. Graham, *Old and New Problems and Results in Combinatorial Number Theory*, Monographies de L'Enseignement Mathématique **28** (1980).
- **Solved affirmatively:**
  - I. E. Shparlinski, *On a question of Erdős and Graham*, Arch. Math. (Basel) **78** (2002), 445–448 (`[Sh02]`).
  - A. A. Glibichuk, *Combinatorial properties of sets of residues modulo a prime and the Erdős–Graham problem*, Mat. Zametki **79** (2006), 384–395 (`[Gl06]`).
  - A. A. Glibichuk and S. V. Konyagin, *Additive properties of product sets in fields of prime order*, CRM Proc. Lecture Notes **43** (2007), 279–286 (`arXiv:math/0702729`).
- **Lean 4 formalization:** Clean-room formalization authored in this repository (`bigdegenenergy/jsp-000985-lean`).

## Main Result

In [`JSP985.lean`](JSP985.lean):

- `JSP985.Represents`: predicate asserting that a multiset `s : Multiset ℕ` consists of integers `1 ≤ n ≤ p ^ ε` coprime to `p` whose modular inverses modulo `p` sum to `a : ZMod p`.
- `JSP985.erdos_1180`:
  ```lean
  theorem erdos_1180 : ∀ ε : ℝ, 0 < ε → ∃ C : ℕ, ∀ p : ℕ, p.Prime → ∀ a : ZMod p,
      ∃ s : Multiset ℕ, s.card ≤ C ∧ Represents ε p a s
  ```

## Proof Architecture

Given $\varepsilon > 0$, set $\delta = \min(\varepsilon / 6, 1/20)$ and pick $r \in \mathbb{N}$ with $0.40 \le r\delta \le 0.45$.

1. **Prime-reciprocal set `X`:** For sufficiently large primes $p$, set $M = \lfloor p^\delta \rfloor$ and let $P$ be the primes in $(M/8, M]$. Using Chebyshev's bounds (`Chebyshev.theta_ge` and `Chebyshev.theta_le_log4_mul_x`), $|P| \ge M / (3 \log M)$. Since $r M^{2r} < p$, the map $S \mapsto \sum_{q \in S} q^{-1} \bmod p$ is injective on $r$-subsets of $P$, giving a set $X \subseteq \mathbb{Z}/p\mathbb{Z}$ with $|X| = \binom{|P|}{r} \ge p^{7/20}$ whose elements are sums of $r$ inverses in $[1, p^\delta]$.
2. **Sum-product expansion & Ruzsa's inequality:** Following Glibichuk–Konyagin (2007) Corollaries 3.5–3.7, `A₂ = 3 X² - 3 X²` and `A₃ = 13 X³ - 13 X³` satisfy $|A_3| \ge (p - 1)/2$ once $|X|^3 \ge 2(p - 1)$. Applying Ruzsa's triangle inequality (`Finset.ruzsa_triangle_inequality_sub_add_add`) to $Z = 13 X^3$ yields $(p - 1)|X| \le 2 |U|^2$ for the pure sumset $U = Z + Z = 26 X^3$, hence $|U|^8 > p^5$.
3. **Bilinear exponential sum covering:** Using additive character orthogonality on $\mathbb{Z}/p\mathbb{Z}$ and Cauchy–Schwarz (`vinogradov_bilinear`), $|U|^8 > p^5$ implies $8(U \cdot U) = \mathbb{Z}/p\mathbb{Z}$ (`vinogradov_cover8`), expressing every residue as a sum of at most $5408 r^6$ inverses of $6$-fold products $\le (p^\delta)^6 \le p^\varepsilon$.
4. **Small primes:** For $p < P_0(\varepsilon)$, every $a \in \mathbb{Z}/p\mathbb{Z}$ is represented by `a.val < P₀` copies of $1^{-1}$.

## Verification

Toolchain: `leanprover/lean4:v4.33.1`, Mathlib `v4.33.1` (`0df444a360eaa60ab8c11dca51a86af692955474`).

```bash
lake exe cache get
lake build JSP985
lake env lean --stdin <<'EOF'
import JSP985
#print axioms JSP985.erdos_1180
EOF
```

Expected axioms: `[propext, Classical.choice, Quot.sound]` only.
