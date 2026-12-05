module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Song JuAe, "Congruences on tropical
   rational function semifields and tropical curves", arXiv:2305.04204,
   https://arxiv.org/abs/2305.04204. Original paper copyright (c) 2023 Song JuAe, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04204.Defs

/-!
# Congruences and Congruence Varieties (`arXiv:2305.04204`, Section 3.1–3.9)

Formalization of the first part of Section 3 (`main.tex:234-408`) of Song JuAe,
*Congruences on tropical rational function semifields and tropical curves* (`arXiv:2305.04204`):
cancellativity of the tropical polynomial function semiring, semifield characterizations of
congruences on `TropRatFunc n`, emptiness criteria for congruence varieties, closed-set axioms
via the twisted product congruence, and identification of the tropical Zariski topology with the
Euclidean topology on `Fin n → ℝ`.

## Main declarations

* `Papers.arxiv_2305_04204.lemma_3_1`: Lemma 3.1 (`lemma0`, `main.tex:240-247`), cancellativity
  of `TropPolyFunc n`.
* `Papers.arxiv_2305_04204.lemma_3_4`, `lemma_3_4_nonempty_semifield`,
  `lemma_3_4_nonempty_semifield_iff_zero_only`, `lemma_3_4_quotient_iff_proper`:
  Lemma 3.4 (`lemma2`, `main.tex:269-305`), equivalent semifield characterizations for a
  congruence on `TropRatFunc n`.
* `Papers.arxiv_2305_04204.lemma_3_6`: Lemma 3.6 (`lemma1`, `main.tex:317-325`), emptiness of
  `congruenceVariety E` when a nonzero function is congruent to a nontrivial scalar multiple.
* `Papers.arxiv_2305_04204.lemma_3_7`: Lemma 3.7 (`lemma3`, `main.tex:327-341`), emptiness of
  `congruenceVariety E` when `E.Quotient` is not a semifield over `Trop`.
* `Papers.arxiv_2305_04204.prop_3_8_part1`, `prop_3_8_part2`, `prop_3_8_part3`, `prop_3_8`:
  Proposition 3.8 (`prop0`, `main.tex:346-396`), Zariski closed-set axioms for congruence
  varieties.
* `Papers.arxiv_2305_04204.prop_3_9`, `prop_3_9_isClosed_iff`: Proposition 3.9 (`prop1`,
  `main.tex:400-408`), coincidence of the tropical Zariski topology and the Euclidean topology.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2305_04204

/-! ### Lemma 3.1: Cancellativity of `TropPolyFunc n` -/

/-- **Lemma 3.1** (`lemma0`, `main.tex:240-247`): the tropical polynomial function semiring
`TropPolyFunc n = (polyVanishingCon Set.univ).Quotient` is multiplicatively cancellative. -/
theorem lemma_3_1 (n : ℕ) : IsCancelMulZero (TropPolyFunc n) :=
  Tropical.PolyFunc.instIsCancelMulZero (Fin n)

/-! ### Lemma 3.4: Semifield characterizations of congruences on `TropRatFunc n` -/

/-- **Lemma 3.4** (`lemma2`, `main.tex:269-305`): for any ring congruence `E` on `TropRatFunc n`,
the following are equivalent:
1. Only `0` (`-∞`) is `E`-congruent to `0`.
2. The quotient semiring `E.Quotient` is a semifield (`IsSemifieldRing E.Quotient`).
3. `E` viewed as a subsemiring `Tropical.RatFunc.toSubsemiring E ⊆ TropRatFunc n × TropRatFunc n`
   is a semifield. -/
theorem lemma_3_4 {n : ℕ} (E : RingCon (TropRatFunc n)) :
    List.TFAE
      [∀ f : TropRatFunc n, E f 0 → f = 0,
       Tropical.RatFunc.IsSemifieldRing E.Quotient,
       Tropical.RatFunc.IsSemifieldRing (Tropical.RatFunc.toSubsemiring E)] :=
  Tropical.RatFunc.tfae_congruence_semifield E

/-- Corollary of **Lemma 3.4**: `E.Quotient` admits a `Semifield` structure if and only if
`Tropical.RatFunc.IsSemifieldRing E.Quotient`. -/
theorem lemma_3_4_nonempty_semifield {n : ℕ} (E : RingCon (TropRatFunc n)) :
    Nonempty (Semifield E.Quotient) ↔ Tropical.RatFunc.IsSemifieldRing E.Quotient :=
  Tropical.RatFunc.nonempty_semifield_quotient_iff E

/-- Corollary of **Lemma 3.4**: `E.Quotient` admits a `Semifield` structure if and only if only
`0` is `E`-congruent to `0`. -/
theorem lemma_3_4_nonempty_semifield_iff_zero_only {n : ℕ} (E : RingCon (TropRatFunc n)) :
    Nonempty (Semifield E.Quotient) ↔ ∀ f : TropRatFunc n, E f 0 → f = 0 :=
  (lemma_3_4_nonempty_semifield E).trans ((lemma_3_4 E).out 2 1)

/-- Corollary of **Lemma 3.4** (`main.tex:293-294`): for a congruence `E` on `TropRatFunc n`,
`E.Quotient` is a semifield if and only if `E` is proper (`E ≠ ⊤`). -/
theorem lemma_3_4_quotient_iff_proper {n : ℕ} (E : RingCon (TropRatFunc n)) :
    Tropical.RatFunc.IsSemifieldRing E.Quotient ↔ IsProperCon E := by
  rw [isProperCon_iff_nontrivial_quotient]
  constructor
  · exact fun h ↦ ((Tropical.RatFunc.isSemifieldRing_iff E.Quotient).mp h).1
  · intro hnt
    refine ((lemma_3_4 E).out 1 2).mp fun f hf ↦ ?_
    by_contra hf0
    have h10 : E 1 0 := by
      have hmul := E.mul hf (E.refl f⁻¹)
      rwa [mul_inv_cancel₀ hf0, zero_mul] at hmul
    have hall : ∀ g : TropRatFunc n, E g 0 := fun g ↦ by
      have hmul := E.mul (E.refl g) h10
      rwa [mul_one, mul_zero] at hmul
    obtain ⟨a, b, hab⟩ := hnt
    induction a using Quotient.inductionOn' with
    | h x =>
      induction b using Quotient.inductionOn' with
      | h y =>
        exact hab (Quotient.sound' (E.trans (hall x) (E.symm (hall y))))

/-! ### Lemmas 3.6 and 3.7: Emptiness criteria for congruence varieties -/

/-- **Lemma 3.6** (`lemma1`, `main.tex:317-325`): if there exist a nonzero tropical rational
function `f` and a tropical scalar `t ≠ 1` (`t ≠ 0` in additive tropical notation) such that
`E f (f * C t)`, then `congruenceVariety E = ∅`. -/
theorem lemma_3_6 {n : ℕ} (E : RingCon (TropRatFunc n))
    (h : ∃ f : TropRatFunc n, f ≠ 0 ∧ ∃ t : Trop, t ≠ 1 ∧ E f (f * Tropical.RatFunc.C (Fin n) t)) :
    congruenceVariety E = ∅ :=
  Tropical.RatFunc.congruenceVariety_eq_empty_of_rel_mul_const h

/-- **Lemma 3.7** (`lemma3`, `main.tex:327-341`): if the quotient `E.Quotient` is not a semifield
over `Trop`, then `congruenceVariety E = ∅`. -/
theorem lemma_3_7 {n : ℕ} (E : RingCon (TropRatFunc n))
    (h : ¬ IsSemifieldOverTrop E.Quotient) : congruenceVariety E = ∅ := by
  by_cases hsf : Tropical.RatFunc.IsSemifieldRing E.Quotient
  · have hnotinj : ¬ Function.Injective (algebraMap Trop E.Quotient) :=
      fun hinj ↦ h ((isSemifieldOverTrop_iff E.Quotient).mpr ⟨hsf, hinj⟩)
    unfold Function.Injective at hnotinj
    push Not at hnotinj
    obtain ⟨t₁, t₂, heq, hne⟩ := hnotinj
    have hC : ∀ t : Trop,
        Tropical.RatFunc.C (Fin n) t = algebraMap Trop (TropRatFunc n) t := fun t ↦ by
      simpa only [Algebra.algebraMap_self, RingHom.id_apply] using
        AlgHom.commutes (Tropical.RatFunc.C (Fin n)) t
    have hrel : E (Tropical.RatFunc.C (Fin n) t₁) (Tropical.RatFunc.C (Fin n) t₂) := by
      rw [hC t₁, hC t₂]
      exact E.eq.mp heq
    have hcases : ∃ u₁ u₂ : Trop, u₁ ≠ 0 ∧ u₁ ≠ u₂ ∧
        E (Tropical.RatFunc.C (Fin n) u₁) (Tropical.RatFunc.C (Fin n) u₂) := by
      by_cases ht₁ : t₁ = 0
      · exact ⟨t₂, t₁, fun ht₂ ↦ hne (ht₁.trans ht₂.symm), hne.symm, E.symm hrel⟩
      · exact ⟨t₁, t₂, ht₁, hne, hrel⟩
    obtain ⟨u₁, u₂, hu₁, hu₁₂, hurel⟩ := hcases
    have hmul :
        E (Tropical.RatFunc.C (Fin n) u₁ * Tropical.RatFunc.C (Fin n) u₁⁻¹)
          (Tropical.RatFunc.C (Fin n) u₂ * Tropical.RatFunc.C (Fin n) u₁⁻¹) :=
      E.mul hurel (E.refl _)
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hu₁, map_one] at hmul
    refine lemma_3_6 E ⟨1, one_ne_zero, u₂ * u₁⁻¹, ?_, by simpa only [one_mul] using hmul⟩
    intro h1
    apply hu₁₂
    calc u₁ = 1 * u₁ := (one_mul u₁).symm
      _ = (u₂ * u₁⁻¹) * u₁ := by rw [h1]
      _ = u₂ * (u₁⁻¹ * u₁) := mul_assoc _ _ _
      _ = u₂ := by rw [inv_mul_cancel₀ hu₁, mul_one]
  · have hnotzero : ¬ (∀ f : TropRatFunc n, E f 0 → f = 0) :=
      fun hz ↦ hsf (((lemma_3_4 E).out 1 2).mp hz)
    push Not at hnotzero
    obtain ⟨f, hf0, hfne⟩ := hnotzero
    refine lemma_3_6 E ⟨f, hfne, 0, zero_ne_one, ?_⟩
    simpa only [map_zero, mul_zero] using hf0

/-! ### Proposition 3.8: Closed-set axioms for congruence varieties -/

/-- The supremum `⨆ lam, E lam` of a family of congruences coincides with the congruence
generated by their set-theoretic union `⋃ lam, E lam` (`main.tex:349`). -/
theorem iSup_eq_ringConGen_union {n : ℕ} {Λ : Type*} (E : Λ → RingCon (TropRatFunc n)) :
    (⨆ lam, E lam) = ringConGen (fun f g ↦ ∃ lam, E lam f g) := by
  apply le_antisymm
  · exact iSup_le fun lam f g hfg ↦ RingConGen.Rel.of f g ⟨lam, hfg⟩
  · rw [RingCon.ringConGen_le]
    rintro f g ⟨lam, hfg⟩
    exact le_iSup E lam hfg

/-- **Proposition 3.8, part (1)** (`prop0`, `main.tex:353`): the congruence variety of the trivial
congruence `⊥` is `Set.univ` (`ℝⁿ`), and that of the improper congruence `⊤` is `∅`. -/
theorem prop_3_8_part1 (n : ℕ) :
    congruenceVariety (⊥ : RingCon (TropRatFunc n)) = Set.univ ∧
      congruenceVariety (⊤ : RingCon (TropRatFunc n)) = ∅ :=
  ⟨Tropical.RatFunc.congruenceVariety_bot, Tropical.RatFunc.congruenceVariety_top⟩

/-- **Proposition 3.8, part (2)** (`prop0`, `main.tex:355`): the congruence variety of the
congruence `⨆ lam, E lam` generated by a family `{E_λ}_{λ ∈ Λ}` equals the intersection of the
congruence varieties `⋂ lam, congruenceVariety (E lam)`. -/
theorem prop_3_8_part2 {n : ℕ} {Λ : Type*} (E : Λ → RingCon (TropRatFunc n)) :
    congruenceVariety (⨆ lam, E lam) = ⋂ lam, congruenceVariety (E lam) :=
  Tropical.RatFunc.congruenceVariety_iSup E

/-- **Proposition 3.8, part (3)** (`prop0`, `main.tex:357`): the congruence variety of the
twisted product congruence `twistedCon F₁ F₂` equals the union
`congruenceVariety F₁ ∪ congruenceVariety F₂`. -/
theorem prop_3_8_part3 {n : ℕ} (F₁ F₂ : RingCon (TropRatFunc n)) :
    congruenceVariety (twistedCon F₁ F₂) = congruenceVariety F₁ ∪ congruenceVariety F₂ :=
  Tropical.RatFunc.congruenceVariety_twistedCon F₁ F₂

/-- **Proposition 3.8** (`prop0`, `main.tex:346-396`): congruence varieties of congruences on
`TropRatFunc n` satisfy the closed-set axioms for a topology on `Fin n → ℝ`. -/
theorem prop_3_8 {n : ℕ} {Λ : Type*} (E : Λ → RingCon (TropRatFunc n))
    (F₁ F₂ : RingCon (TropRatFunc n)) :
    (congruenceVariety (⊥ : RingCon (TropRatFunc n)) = Set.univ ∧
        congruenceVariety (⊤ : RingCon (TropRatFunc n)) = ∅) ∧
      congruenceVariety (⨆ lam, E lam) = ⋂ lam, congruenceVariety (E lam) ∧
      congruenceVariety (twistedCon F₁ F₂) = congruenceVariety F₁ ∪ congruenceVariety F₂ :=
  ⟨prop_3_8_part1 n, prop_3_8_part2 E, prop_3_8_part3 F₁ F₂⟩

/-! ### Proposition 3.9: Tropical Zariski topology equals Euclidean topology -/

/-- **Proposition 3.9** (`prop1`, `main.tex:400-408`): the tropical Zariski topology on
`Fin n → ℝ`, whose closed sets are the congruence varieties of congruences on `TropRatFunc n`,
coincides with the standard Euclidean topology on `Fin n → ℝ`. -/
theorem prop_3_9 (n : ℕ) :
    Tropical.RatFunc.tropicalZariskiTopology n = (inferInstance : TopologicalSpace (Fin n → ℝ)) :=
  Tropical.RatFunc.tropicalZariskiTopology_eq_euclidean n

/-- Equivalent closed-set form of **Proposition 3.9** (`prop1`, `main.tex:400-408`): a subset
`C ⊆ (Fin n → ℝ)` is Euclidean-closed if and only if it is the congruence variety of some
congruence `E` on `TropRatFunc n`. -/
theorem prop_3_9_isClosed_iff {n : ℕ} (C : Set (Fin n → ℝ)) :
    IsClosed C ↔ ∃ E : RingCon (TropRatFunc n), congruenceVariety E = C :=
  Tropical.RatFunc.isClosed_iff_exists_congruenceVariety C

end Papers.arxiv_2305_04204

end
