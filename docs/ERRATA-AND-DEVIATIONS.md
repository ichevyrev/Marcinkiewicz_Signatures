# Errata and deviations

The [manifest](frozen-anchors.json) identifies the manuscript by its SHA-256 digest. The counts below group related differences by topic. An erratum means an error in a mathematical assertion. Differences in formulation, proof or scope are listed as deviations.

| Source | Errata | Deviations |
|---|---:|---:|
| [A Marcinkiewicz theorem for polynomial signature cumulants](../marcinkiewicz_finite.tex) | 0 | 4 |

### Errata

No known erratum affects Theorem 1. The [Lean theorem](../Marcinkiewicz/Main.lean) uses the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

### Deviations

1. **Theorem 1 and Section 2.** Lean represents tensor series by word coefficients and uses [shuffle identities](../Marcinkiewicz/Grouplike.lean) for grouplikeness. The hypothesis on the expectation uses `HasSum` for each word, including the empty word. The [scalar term argument](../Marcinkiewicz/Scalar.lean) gives $A_0=0$.
2. **Corollary 5.** The manuscript uses unitarity to deduce the spectral sign. The [Lean proof](../Marcinkiewicz/SkewSpectral.lean#L33) obtains the same sign from Proposition 4 and a vanishing trace dual.
3. **Lemmas 6 and 7.** The [measurement comparison](../Marcinkiewicz/EmpiricalEstimate.lean#L118) and [product-state estimate](../Marcinkiewicz/ProductStateEstimate.lean#L46) have the manuscript's $1/n$ bounds. Both use a [count of repeated sites](../Marcinkiewicz/SiteAssignment.lean#L41). The convergence results also have independent proofs by [compression](../Marcinkiewicz/CutoffWord.lean#L93) and [Cauchy–Schwarz](../Marcinkiewicz/ProductStateMoments.lean#L118).
4. **Corollary 13.** The [main theorem](../Marcinkiewicz/Main.lean) classifies the polynomial for a given random series. The stochastic construction and identification of its law in Section 10 are outside the Lean development.

See the [detailed comparison](reviews/finite-manuscript-alignment.md) for individual statements and proofs.
