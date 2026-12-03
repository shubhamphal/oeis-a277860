# Unconditional Proof of Zhi-Wei Sun's Supercongruence Conjectures for OEIS A277860

Lean 4 formalization and companion AMS paper proving both open supercongruence conjectures posed by Zhi-Wei Sun in [OEIS A277860](https://oeis.org/A277860) (November 2, 2016; also Conjecture 17 of Zhi-Wei Sun, *Nanjing Univ. J. Math. Biquarterly* **36** (2019), no. 1, 1--99, and open equation (1.3) of C. Wang and Zhi-Wei Sun, *J. Math. Anal. Appl.* **505** (2022), no. 1, Article 125575).

## Main results

For $k \ge 0$, set $t(k) = \binom{4k}{2k+1}\binom{2k}{k}$, $a(n) = \sum_{k=0}^{n-1} t(k)\,48^{n-1-k}$, and $S(m) = \sum_{k=0}^{m-1} t(k)/48^k \in \mathbb{Q}$. Importing only `Mathlib.NumberTheory.BernoulliPolynomials` and `Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity`, namespace `OeisA277860` proves:

1. **Dwork-type all-$n$ supercongruence** (`OeisA277860.oeis_a277860_series`): For every prime $p > 3$ and every integer $n \ge 1$ (including indices divisible by arbitrary powers of $p$),
   $$\frac{\bigl(S(pn) - (p/3)\,S(n)\bigr)\,48^n}{(pn)^2 \binom{4n}{2n}\binom{2n}{n}} \equiv \frac{5}{3}\,B_{p-2}\left(\frac{1}{3}\right) \pmod{p},$$
   where $(p/3)$ is the Legendre symbol (`legendreSym 3 (p : ℤ)`) and $B_{p-2}$ is the Bernoulli polynomial (`Polynomial.bernoulli (p - 2)`).
2. **Prime-index modulus-$p^3$ supercongruence** (`OeisA277860.oeis_a277860_prime`): For every prime $p > 3$,
   $$a(p) \equiv \frac{5}{12}\,p^2 B_{p-2}\left(\frac{1}{3}\right) \pmod{p^3}.$$
3. **Full conjunction** (`OeisA277860.oeis_a277860`): Combines both congruences above, with rational congruence modulo $p^e$ defined directly by `QCong x y p e` ($x - y = p^e u / v$ for integers $u, v$ with $p \nmid v$).

The prime-index evaluation combines a rational Wilf--Zeilberger decomposition of $S(n)$ with a closed system of cyclotomic harmonic sums evaluated via finite polylogarithms over $\mathbb{Q}(\sqrt{-3})$. The all-$n$ congruence embeds $S(m)$ into a one-parameter hypergeometric family and constructs a purely rational Morita $p$-adic Gamma and Teichmueller contraction in a three-jet power-series algebra with controlled $p$-adic slope, eliminating the linear operator remainder via deformed Zeilberger evaluations at odd prime powers.

## Repository layout

- `OeisA277860.lean`: Complete Lean 4 formalization (7,466 lines; 4 public definitions and 3 exported theorems; standard axioms `propext`, `Classical.choice`, `Quot.sound` only).
- `Challenge.lean`, `Solution.lean`, `comparator.json`: Challenge/solution verification interface for [`leanprover/comparator`](https://github.com/leanprover/comparator).
- `paper/oeis_a277860.tex`, `paper/oeis_a277860.pdf`: Companion 13-page AMS paper.
- `formalization.yaml`: Formalization metadata (`v0.4`).
- `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`: Lean `v4.35.0-rc2` and Mathlib configuration.

## Building

```bash
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

## License

Released under the [Apache License 2.0](LICENSE) by Shubham Milind Phal and Gemini (Google DeepMind).
