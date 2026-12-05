module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahito Hayashi, "Secure network coding
   with adaptive and active attack", arXiv:2311.10297 (v1), https://arxiv.org/abs/2311.10297v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_10297.UnicastRelayConverse
public import Papers.arxiv_2311_10297.UnicastRelayCapacity

/-!
# Operational Capacity Equalities for Unicast Relay Networks

Full operational capacity equalities and linear-code achievability for Theorem 2 (`\Label{TT3}`,
`\Label{Cap-1}`, `\Label{Cap-2}`) in Section 10 (`\Label{S8}`) of Masahito Hayashi, *"Secure
network coding with adaptive and active attack"* (`arXiv:2311.10297v1`, lines 831–857), combining
the operational converses of `UnicastRelayConverse.lean` and the adaptive+active linear code
constructions of `UnicastRelayCapacity.lean`, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_10297.unicastCapacity1_eq_capacityFormula1`,
  `Papers.arxiv_2311_10297.unicastCapacity1Passive_eq_capacityFormula1`:
  equality of the adaptive+active and passive operational capacities with intermediate randomness
  and `N.capacityFormula1` over any prime-power alphabet of cardinality `N.q`.
- `Papers.arxiv_2311_10297.unicastCapacity2_eq_capacityFormula2`,
  `Papers.arxiv_2311_10297.unicastCapacity2Passive_eq_capacityFormula2`:
  equality of the adaptive+active and passive operational capacities without intermediate randomness
  and `N.capacityFormula2` over any prime-power alphabet of cardinality `N.q`.
- `Papers.arxiv_2311_10297.unicastCapacity1_eq_unicastCapacity1Passive`,
  `Papers.arxiv_2311_10297.unicastCapacity2_eq_unicastCapacity2Passive`:
  adaptive+active attacks do not reduce operational capacity relative to static passive attacks.
- `Papers.arxiv_2311_10297.theorem2_unicastRelayCapacity`:
  bundled Theorem 2 (`\Label{TT3}`, `\Label{Cap-1}`, `\Label{Cap-2}`) statement over any finite
  field `A` of cardinality `N.q`, giving all four capacity equalities together with zero-error,
  adaptive+active secret `A`-linear codes attaining both $C_1$ and $C_2$.
- `Papers.arxiv_2311_10297.exists_nonvacuous_theorem2_unicastRelayCapacity`:
  unconditional non-vacuity witness on a $2$-layer network over $\mathbb{F}_2$ showing the strict
  operational separation $C_2 = 1/2 < 1 = C_1$.

## Source correspondence

In `Hayashi2.tex` (`\Label{S8}`, lines 831–857):
- Theorem 2 (`\Label{TT3}`, `\Label{Cap-1}`, `\Label{Cap-2}`):
  `unicastCapacity1_eq_capacityFormula1`, `unicastCapacity1Passive_eq_capacityFormula1`,
  `unicastCapacity2_eq_capacityFormula2`, `unicastCapacity2Passive_eq_capacityFormula2`,
  `unicastCapacity1_eq_unicastCapacity1Passive`, `unicastCapacity2_eq_unicastCapacity2Passive`,
  `theorem2_unicastRelayCapacity`.

## Formalization Notes

See `Papers/arxiv_2311_10297/README.md` for scope and companion-module notes.
-/

public section
noncomputable section

namespace Papers.arxiv_2311_10297

private lemma bddAbove_achievableRates1 {c : ℕ} [NeZero c] (N : UnicastRelayNetwork c) (A : Type)
    [Fintype A] (hcardA : Fintype.card A = N.q) : BddAbove (achievableRates1 N A) :=
  ⟨N.capacityFormula1, fun _ hR ↦ by
    obtain ⟨_, hn, C, hc, hs, rfl⟩ := (mem_achievableRates1 N A).mp hR
    exact rate_le_capacityFormula1_of_passiveSecret hcardA hn C hc
      (C.isPassiveSecret_of_isAdaptiveActiveSecret hs)⟩

private lemma bddAbove_achievableRates1Passive {c : ℕ} [NeZero c] (N : UnicastRelayNetwork c)
    (A : Type) [Fintype A] (hcardA : Fintype.card A = N.q) :
    BddAbove (achievableRates1Passive N A) :=
  ⟨N.capacityFormula1, fun _ hR ↦ by
    obtain ⟨_, hn, C, hc, hs, rfl⟩ := (mem_achievableRates1Passive N A).mp hR
    exact rate_le_capacityFormula1_of_passiveSecret hcardA hn C hc hs⟩

private lemma bddAbove_achievableRates2 {c : ℕ} [NeZero c] (N : UnicastRelayNetwork c) (A : Type)
    [Fintype A] (hcardA : Fintype.card A = N.q) : BddAbove (achievableRates2 N A) :=
  ⟨N.capacityFormula2, fun _ hR ↦ by
    obtain ⟨_, hn, C, hno, hc, hs, rfl⟩ := (mem_achievableRates2 N A).mp hR
    exact rate_le_capacityFormula2_of_noIntermediateRand hcardA hn C hno hc
      (C.isPassiveSecret_of_isAdaptiveActiveSecret hs)⟩

private lemma bddAbove_achievableRates2Passive {c : ℕ} [NeZero c] (N : UnicastRelayNetwork c)
    (A : Type) [Fintype A] (hcardA : Fintype.card A = N.q) :
    BddAbove (achievableRates2Passive N A) :=
  ⟨N.capacityFormula2, fun _ hR ↦ by
    obtain ⟨_, hn, C, hno, hc, hs, rfl⟩ := (mem_achievableRates2Passive N A).mp hR
    exact rate_le_capacityFormula2_of_noIntermediateRand hcardA hn C hno hc hs⟩

/-- Over any prime-power alphabet `A` of cardinality $q = p^a$, the adaptive+active operational
capacity $C_1$ with intermediate randomness equals `N.capacityFormula1`. -/
theorem unicastCapacity1_eq_capacityFormula1 {c p a : ℕ} [NeZero c] [Fact p.Prime]
    (N : UnicastRelayNetwork c) (ha : 0 < a) (hq : N.q = p ^ a)
    (A : Type) [Fintype A] (hcardA : Fintype.card A = N.q) :
    unicastCapacity1 N A = N.capacityFormula1 := by
  refine le_antisymm (unicastCapacity1_le_capacityFormula1 N A hcardA) ?_
  obtain ⟨n, hn, C, hc, hs, hr⟩ := exists_code_achieving_capacityFormula1 N ha hq A hcardA
  rw [unicastCapacity1_def]
  exact le_csSup (bddAbove_achievableRates1 N A hcardA)
    ((mem_achievableRates1 N A).mpr ⟨n, hn, C, hc, hs, hr.symm⟩)

/-- Over any prime-power alphabet `A` of cardinality $q = p^a$, the passive operational capacity
$C_1^{\mathrm{pas}}$ with intermediate randomness equals `N.capacityFormula1`. -/
theorem unicastCapacity1Passive_eq_capacityFormula1 {c p a : ℕ} [NeZero c] [Fact p.Prime]
    (N : UnicastRelayNetwork c) (ha : 0 < a) (hq : N.q = p ^ a)
    (A : Type) [Fintype A] (hcardA : Fintype.card A = N.q) :
    unicastCapacity1Passive N A = N.capacityFormula1 := by
  refine le_antisymm (unicastCapacity1Passive_le_capacityFormula1 N A hcardA) ?_
  obtain ⟨n, hn, C, hc, hs, hr⟩ := exists_code_achieving_capacityFormula1 N ha hq A hcardA
  rw [unicastCapacity1Passive_def]
  exact le_csSup (bddAbove_achievableRates1Passive N A hcardA)
    (achievableRates1_subset_achievableRates1Passive N A
      ((mem_achievableRates1 N A).mpr ⟨n, hn, C, hc, hs, hr.symm⟩))

/-- Over any prime-power alphabet `A` of cardinality $q = p^a$, the adaptive+active operational
capacity $C_2$ without intermediate randomness equals `N.capacityFormula2`. -/
theorem unicastCapacity2_eq_capacityFormula2 {c p a : ℕ} [NeZero c] [Fact p.Prime]
    (N : UnicastRelayNetwork c) (ha : 0 < a) (hq : N.q = p ^ a)
    (A : Type) [Fintype A] (hcardA : Fintype.card A = N.q) :
    unicastCapacity2 N A = N.capacityFormula2 := by
  refine le_antisymm (unicastCapacity2_le_capacityFormula2 N A hcardA) ?_
  obtain ⟨n, hn, C, hno, hc, hs, hr⟩ := exists_code_achieving_capacityFormula2 N ha hq A hcardA
  rw [unicastCapacity2_def]
  exact le_csSup (bddAbove_achievableRates2 N A hcardA)
    ((mem_achievableRates2 N A).mpr ⟨n, hn, C, hno, hc, hs, hr.symm⟩)

/-- Over any prime-power alphabet `A` of cardinality $q = p^a$, the passive operational capacity
$C_2^{\mathrm{pas}}$ without intermediate randomness equals `N.capacityFormula2`. -/
theorem unicastCapacity2Passive_eq_capacityFormula2 {c p a : ℕ} [NeZero c] [Fact p.Prime]
    (N : UnicastRelayNetwork c) (ha : 0 < a) (hq : N.q = p ^ a)
    (A : Type) [Fintype A] (hcardA : Fintype.card A = N.q) :
    unicastCapacity2Passive N A = N.capacityFormula2 := by
  refine le_antisymm (unicastCapacity2Passive_le_capacityFormula2 N A hcardA) ?_
  obtain ⟨n, hn, C, hno, hc, hs, hr⟩ := exists_code_achieving_capacityFormula2 N ha hq A hcardA
  rw [unicastCapacity2Passive_def]
  exact le_csSup (bddAbove_achievableRates2Passive N A hcardA)
    (achievableRates2_subset_achievableRates2Passive N A
      ((mem_achievableRates2 N A).mpr ⟨n, hn, C, hno, hc, hs, hr.symm⟩))

/-- Adaptive+active attacks do not reduce the operational capacity with intermediate randomness
compared to static passive attacks over any prime-power alphabet. -/
theorem unicastCapacity1_eq_unicastCapacity1Passive {c p a : ℕ} [NeZero c] [Fact p.Prime]
    (N : UnicastRelayNetwork c) (ha : 0 < a) (hq : N.q = p ^ a)
    (A : Type) [Fintype A] (hcardA : Fintype.card A = N.q) :
    unicastCapacity1 N A = unicastCapacity1Passive N A :=
  (unicastCapacity1_eq_capacityFormula1 N ha hq A hcardA).trans
    (unicastCapacity1Passive_eq_capacityFormula1 N ha hq A hcardA).symm

/-- Adaptive+active attacks do not reduce the operational capacity without intermediate randomness
compared to static passive attacks over any prime-power alphabet. -/
theorem unicastCapacity2_eq_unicastCapacity2Passive {c p a : ℕ} [NeZero c] [Fact p.Prime]
    (N : UnicastRelayNetwork c) (ha : 0 < a) (hq : N.q = p ^ a)
    (A : Type) [Fintype A] (hcardA : Fintype.card A = N.q) :
    unicastCapacity2 N A = unicastCapacity2Passive N A :=
  (unicastCapacity2_eq_capacityFormula2 N ha hq A hcardA).trans
    (unicastCapacity2Passive_eq_capacityFormula2 N ha hq A hcardA).symm

/-- Over any finite field `A` of cardinality `N.q`, both the adaptive+active and passive operational
capacities with intermediate randomness equal `N.capacityFormula1`, both capacities without
intermediate randomness equal `N.capacityFormula2`, and both capacities are attained by zero-error,
adaptive+active secret `A`-linear codes. -/
theorem theorem2_unicastRelayCapacity {c : ℕ} [NeZero c] (N : UnicastRelayNetwork c)
    (A : Type) [Field A] [Fintype A] (hcardA : Fintype.card A = N.q) :
    unicastCapacity1 N A = N.capacityFormula1 ∧
    unicastCapacity1Passive N A = N.capacityFormula1 ∧
    unicastCapacity2 N A = N.capacityFormula2 ∧
    unicastCapacity2Passive N A = N.capacityFormula2 ∧
    (∃ n₁ > 0, ∃ C₁ : UnicastRelayCode N A n₁,
      C₁.IsLinearCode A ∧ C₁.IsCorrect ∧ C₁.IsAdaptiveActiveSecret ∧
        C₁.rate = N.capacityFormula1) ∧
    (∃ n₂ > 0, ∃ C₂ : UnicastRelayCode N A n₂,
      C₂.IsLinearCode A ∧ C₂.NoIntermediateRand ∧ C₂.IsCorrect ∧ C₂.IsAdaptiveActiveSecret ∧
        C₂.rate = N.capacityFormula2) := by
  obtain ⟨p, _, a, hp, hcardAp⟩ := FiniteField.card' A
  let _ : Fact p.Prime := ⟨hp⟩
  have hq : N.q = p ^ (a : ℕ) := hcardA.symm.trans hcardAp
  exact
    ⟨unicastCapacity1_eq_capacityFormula1 N a.pos hq A hcardA,
     unicastCapacity1Passive_eq_capacityFormula1 N a.pos hq A hcardA,
     unicastCapacity2_eq_capacityFormula2 N a.pos hq A hcardA,
     unicastCapacity2Passive_eq_capacityFormula2 N a.pos hq A hcardA,
     exists_linearCode_achieving_capacityFormula1 N A hcardA,
     exists_linearCode_achieving_capacityFormula2 N A hcardA⟩

/-- Unconditional non-vacuity witness: there exist a $2$-layer unicast relay network `N` and a
finite field `A` of cardinality `N.q` satisfying the hypotheses of the operational capacity
theorem with the strict operational separation `unicastCapacity2 N A < unicastCapacity1 N A`. -/
theorem exists_nonvacuous_theorem2_unicastRelayCapacity :
    ∃ (N : UnicastRelayNetwork 2) (A : Type) (_ : Field A) (_ : Fintype A),
      Fintype.card A = N.q ∧
      unicastCapacity2 N A = 1 / 2 ∧ unicastCapacity1 N A = 1 ∧
      unicastCapacity2 N A < unicastCapacity1 N A := by
  obtain ⟨N, A, _, _, hcard, hC2, hC1, _, _, _⟩ :=
    exists_nonvacuous_unicastRelayNetwork_and_linearCodes
  obtain ⟨h1, _, h2, _, _, _⟩ := theorem2_unicastRelayCapacity N A hcard
  exact ⟨N, A, inferInstance, inferInstance, hcard, h2.trans hC2, h1.trans hC1, by linarith⟩

end Papers.arxiv_2311_10297

end
