module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Adlifard, Sh. Niknejad, R. Nikandish,
   "Metric dimension in a prime ideal sum graph of a commutative ring", arXiv:2303.05931v1,
   https://arxiv.org/abs/2303.05931v1, DOI: https://doi.org/10.1142/s0219498825501300. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2303_05931.ArtinianLocalPIR
public import Papers.arxiv_2303_05931.MixedProducts

/-!
# Counterexamples for Corollary 3.2 and Sharpness Examples (Example 3.2)

This module formalizes:
1. Concrete counterexamples to the unguarded `+ 2` constant in Corollary 3.2
   (`\label{isomorphismqwen}`):
   - `corollary_3_2_counterexample_four_zmod8`: `n = 4, m = 0, k = 0` on
     `(Fin 4 → ZMod 8) × (Fin 0 → ZMod 4) × (Fin 0 → ZMod 2)`, where
     `dim_M(PIS(R)) = 174 ≠ |A(R)^*| - 3 ^ 4 + 2 = 175`;
   - `corollary_3_2_counterexample_four_four_four`: `n = 4, m = 4, k = 4` on
     `(Fin 4 → ZMod 8) × (Fin 4 → ZMod 4) × (Fin 4 → ZMod 2)`, where all three blocks are
     non-empty and `dim_M(PIS(R)) ≠ |A(R)^*| - 3 ^ 8 * 2 ^ 4 + 2 * 4 + 4 + 2`;
   - `corollary_3_2_counterexample_zero_zero_zero`: `n = 0, m = 0, k = 0` (trivial product ring),
     where `dim_M(PIS(R)) = 0` whereas the integer formula evaluates to `1`.
2. Example 3.2 (`main.tex:583-637`), demonstrating why `n, m, k ∉ {1, 2, 3}` is required in
   Corollary 3.2:
   - `example_3_2_part1`: `R = ZMod 4 × ZMod 2` (`n = 0, m = 1, k = 1`), where
     `dim_M(PIS(R)) = 2 ≠ 3`;
   - `example_3_2_part2`: `R = ZMod 4 × ZMod 2 × ZMod 2` (`n = 0, m = 1, k = 2`), where
     `dim_M(PIS(R)) = 3 ≠ 4`.
-/

namespace Papers.arxiv_2303_05931

public section

open SimpleGraph

/-! ### Concrete factor-ring structure on `ZMod 4` -/

/-- `ZMod 4` is an Artinian ring. -/
theorem isArtinianRing_zmod4 : IsArtinianRing (ZMod 4) :=
  isArtinian_of_finite

private lemma isUnit_zmod4_of_odd {x : ZMod 4} (hx : x = 1 ∨ x = 3) : IsUnit x := by
  rcases hx with rfl | rfl
  · exact isUnit_one
  · exact isUnit_iff_exists_inv.mpr ⟨3, by decide⟩

/-- `ZMod 4` is a local ring. -/
theorem isLocalRing_zmod4 : IsLocalRing (ZMod 4) := by
  have : Nontrivial (ZMod 4) := ⟨⟨0, 1, by decide⟩⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦ ?_
  fin_cases a <;> dsimp only
  · exact Or.inr (isUnit_zmod4_of_odd (Or.inl rfl))
  · exact Or.inl (isUnit_zmod4_of_odd (Or.inl rfl))
  · exact Or.inr (isUnit_zmod4_of_odd (Or.inr rfl))
  · exact Or.inl (isUnit_zmod4_of_odd (Or.inr rfl))

/-- `ZMod 4` has a unique non-trivial ideal, namely `(2)`. -/
theorem card_nonTrivialIdeal_zmod4 : Nat.card (NonTrivialIdeal (ZMod 4)) = 1 := by
  let I2 : Ideal (ZMod 4) := Ideal.span {(2 : ZMod 4)}
  have h0 : I2 ≠ ⊥ := fun h ↦ by
    have hm : (2 : ZMod 4) ∈ (⊥ : Ideal (ZMod 4)) := h ▸ Ideal.subset_span (Set.mem_singleton 2)
    exact (by decide : (2 : ZMod 4) ≠ 0) (Ideal.mem_bot.mp hm)
  have h1 : I2 ≠ ⊤ := fun h ↦ by
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (h ▸ (Submodule.mem_top : (1 : ZMod 4) ∈ ⊤))
    fin_cases r <;> revert hr <;> decide
  let nt2 : NonTrivialIdeal (ZMod 4) := ⟨I2, h0, h1⟩
  have hall : ∀ I : NonTrivialIdeal (ZMod 4), I = nt2 := by
    intro I
    have hnu1 : (1 : ZMod 4) ∉ I.1 := fun hm ↦
      I.2.2 (Ideal.eq_top_of_isUnit_mem I.1 hm (isUnit_zmod4_of_odd (Or.inl rfl)))
    have hnu3 : (3 : ZMod 4) ∉ I.1 := fun hm ↦
      I.2.2 (Ideal.eq_top_of_isUnit_mem I.1 hm (isUnit_zmod4_of_odd (Or.inr rfl)))
    have h2 : (2 : ZMod 4) ∈ I.1 := by
      by_contra h2m
      apply I.2.1
      refine le_antisymm (fun x hx ↦ ?_) bot_le
      rw [Ideal.mem_bot]
      fin_cases x
      · rfl
      · exact (hnu1 hx).elim
      · exact (h2m hx).elim
      · exact (hnu3 hx).elim
    apply Subtype.ext
    refine le_antisymm (fun x hx ↦ ?_) ((Ideal.span_singleton_le_iff_mem _).mpr h2)
    rw [Ideal.mem_span_singleton]
    fin_cases x <;> dsimp only
    · exact ⟨0, rfl⟩
    · exact (hnu1 hx).elim
    · exact ⟨1, rfl⟩
    · exact (hnu3 hx).elim
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun a b ↦ (hall a).trans (hall b).symm⟩, ⟨nt2⟩⟩

/-- `ZMod 4` satisfies `HasUniqueNonTrivialIdeal`. -/
theorem hasUniqueNonTrivialIdeal_zmod4 : HasUniqueNonTrivialIdeal (ZMod 4) :=
  hasUniqueNonTrivialIdeal_iff_card_eq_one.mpr card_nonTrivialIdeal_zmod4

local instance : IsLocalRing (ZMod 8) := isLocalRing_zmod8

local instance : IsPrincipalIdealRing (ZMod 8) :=
  isPrincipalIdealRing_of_card_nonTrivialIdeal_eq_two card_nonTrivialIdeal_zmod8

local instance : IsLocalRing (ZMod 4) := isLocalRing_zmod4

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ### Counterexamples to the unguarded Corollary 3.2 (`\label{isomorphismqwen}`) -/

/-- Counterexample to the unguarded `+ 2` constant in Corollary 3.2 at `(n, m, k) = (4, 4, 4)`
with all three factor blocks non-empty:
on `R = (Fin 4 → ZMod 8) × (Fin 4 → ZMod 4) × (Fin 4 → ZMod 2)`, all hypotheses of Corollary 3.2
hold (`4 ∉ {1, 2, 3}`), yet `dim_M(PIS(R)) ≠ |A(R)^*| - 3 ^ (4 + 4) * 2 ^ 4 + 2 * 4 + 4 + 2`. -/
theorem corollary_3_2_counterexample_four_four_four :
    let R := MixedRing (fun _ : Fin 4 ↦ ZMod 8) (fun _ : Fin 4 ↦ ZMod 4) (fun _ : Fin 4 ↦ ZMod 2)
    (primeIdealSumGraph R).metricDim =
        Nat.card (NonTrivialIdeal R) - 3 ^ (4 + 4) * 2 ^ 4 + 2 * 4 + 4 + 1 ∧
      (primeIdealSumGraph R).metricDim ≠
        Nat.card (NonTrivialIdeal R) - 3 ^ (4 + 4) * 2 ^ 4 + 2 * 4 + 4 + 2 := by
  intro R
  have hrep := corollary_3_2_repaired_pos
    (fun _ : Fin 4 ↦ ZMod 8) (fun _ : Fin 4 ↦ ZMod 4) (fun _ : Fin 4 ↦ ZMod 2)
    (RingEquiv.refl R) (RingEquiv.refl _) (RingEquiv.refl _) (RingEquiv.refl _)
    (by decide) (by decide) (by decide)
    (fun _ ↦ by rw [card_nonTrivialIdeal_zmod8])
    (fun _ ↦ card_nonTrivialIdeal_zmod4)
  exact ⟨hrep, by omega⟩

/-- Counterexample to the unguarded `+ 2` constant in Corollary 3.2 at `(n, m, k) = (4, 0, 0)`:
on `R = (Fin 4 → ZMod 8) × (Fin 0 → ZMod 4) × (Fin 0 → ZMod 2)`, all hypotheses of Corollary 3.2
hold (`4, 0, 0 ∉ {1, 2, 3}`), yet `dim_M(PIS(R)) = 174` while
`|A(R)^*| - 3 ^ (4 + 0) * 2 ^ 0 + 2 * 0 + 0 + 2 = 175`. -/
theorem corollary_3_2_counterexample_four_zmod8 :
    let R := MixedRing (fun _ : Fin 4 ↦ ZMod 8) (fun _ : Fin 0 ↦ ZMod 4) (fun _ : Fin 0 ↦ ZMod 2)
    (primeIdealSumGraph R).metricDim = 174 ∧
      (primeIdealSumGraph R).metricDim ≠
        Nat.card (NonTrivialIdeal R) - 3 ^ (4 + 0) * 2 ^ 0 + 2 * 0 + 0 + 2 := by
  intro R
  have hrep := corollary_3_2_repaired_pos
    (fun _ : Fin 4 ↦ ZMod 8) (fun _ : Fin 0 ↦ ZMod 4) (fun _ : Fin 0 ↦ ZMod 2)
    (RingEquiv.refl R) (RingEquiv.refl _) (RingEquiv.refl _) (RingEquiv.refl _)
    (by decide) (by decide) (by decide)
    (fun _ ↦ by rw [card_nonTrivialIdeal_zmod8])
    (fun j ↦ Fin.elim0 j)
  let e4 : R ≃+* (Fin 4 → ZMod 8) :=
    { toFun := fun p ↦ p.1
      invFun := fun f ↦ (f, Fin.elim0, Fin.elim0)
      left_inv := fun p ↦
        Prod.ext rfl (Prod.ext (funext fun j ↦ j.elim0) (funext fun t ↦ t.elim0))
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have hdim4 : (primeIdealSumGraph R).metricDim = 174 := by
    rw [metricDim_primeIdealSumGraph_congr e4,
      corollary_3_1_repaired (fun _ : Fin 4 ↦ ZMod 8) (RingEquiv.refl _) (by decide)
        (fun _ ↦ card_nonTrivialIdeal_zmod8)]
    norm_num
  have hlt := three_pow_mul_two_pow_lt_card_nonTrivialIdeal (n := 4) (m := 0) (k := 0) (by decide)
    (R₁ := fun _ ↦ ZMod 8) (fun _ ↦ by rw [card_nonTrivialIdeal_zmod8])
    (R₂ := fun _ ↦ ZMod 4) (fun j ↦ Fin.elim0 j) (F := fun _ ↦ ZMod 2)
  exact ⟨hdim4, by omega⟩

/-- Counterexample to the unguarded `(n, m, k) = (0, 0, 0)` degenerate case in Corollary 3.2:
on the empty-block product `R = (Fin 0 → ZMod 8) × (Fin 0 → ZMod 4) × (Fin 0 → ZMod 2)`,
`0 ∉ {1, 2, 3}`, yet `dim_M(PIS(R)) = 0` while the integer formula evaluates to `1`. -/
theorem corollary_3_2_counterexample_zero_zero_zero :
    let R := MixedRing (fun _ : Fin 0 ↦ ZMod 8) (fun _ : Fin 0 ↦ ZMod 4) (fun _ : Fin 0 ↦ ZMod 2)
    (primeIdealSumGraph R).metricDim = 0 ∧
      ((primeIdealSumGraph R).metricDim : ℤ) ≠
        (Nat.card (NonTrivialIdeal R) : ℤ) - 3 ^ (0 + 0) * 2 ^ 0 + 2 * 0 + 0 + 2 := by
  intro R
  have hsubR : Subsingleton R :=
    ⟨fun a b ↦ Prod.ext (funext fun i ↦ i.elim0)
      (Prod.ext (funext fun j ↦ j.elim0) (funext fun t ↦ t.elim0))⟩
  have hempty : IsEmpty (NonTrivialIdeal R) :=
    ⟨fun I ↦ I.2.2 ((Ideal.eq_top_iff_one I.1).mpr (Subsingleton.elim (0 : R) 1 ▸ I.1.zero_mem))⟩
  have hcard : Nat.card (NonTrivialIdeal R) = 0 := Nat.card_eq_zero.mpr (Or.inl hempty)
  have hgen :
      (primeIdealSumGraph R).IsMetricGenerator ((∅ : Finset (NonTrivialIdeal R)) : Set _) := by
    rw [(primeIdealSumGraph R).isMetricGenerator_iff]
    intro x
    exact hempty.elim x
  have hle0 : (primeIdealSumGraph R).metricDim ≤ 0 := by
    simpa using SimpleGraph.metricDim_le_of_isMetricGenerator hgen
  have hdim0 : (primeIdealSumGraph R).metricDim = 0 := by omega
  refine ⟨hdim0, ?_⟩
  rw [hdim0, hcard]
  norm_num

/-! ### Example 3.2 (`main.tex:583-637`): Sharpness of `n, m, k ∉ {1, 2, 3}` -/

section Example32

private abbrev MixedVert0 (m k : ℕ) : Type :=
  {c : MixedCode 0 m k // c ≠ botMixedCode 0 m k ∧ c ≠ topMixedCode 0 m k}

private def mixedGraph0 (m k : ℕ) : SimpleGraph (MixedVert0 m k) where
  Adj x y := x ≠ y ∧ codePrimeSum x.1 y.1
  symm := ⟨fun x y ⟨hne, hcp⟩ ↦ ⟨hne.symm, by
    rw [codePrimeSum_iff] at hcp ⊢
    rcases hcp with ⟨⟨i, _⟩, _⟩ | ⟨hi, ⟨j, hj, hrest⟩, ht⟩ | ⟨hi, hj, ⟨t, ⟨ht1, ht2⟩, hrest⟩⟩
    · exact Fin.elim0 i
    · right; left
      exact ⟨fun i ↦ Fin.elim0 i,
        ⟨j, by rw [max_comm]; exact hj, fun j' hj' ↦ by rw [max_comm]; exact hrest j' hj'⟩,
        fun t' ↦ by rw [Bool.or_comm]; exact ht t'⟩
    · right; right
      exact ⟨fun i ↦ Fin.elim0 i, fun j' ↦ by rw [max_comm]; exact hj j',
        ⟨t, ⟨ht2, ht1⟩, fun t' ht' ↦ by rw [Bool.or_comm]; exact hrest t' ht'⟩⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private noncomputable def mixedGraph0Iso {m k : ℕ}
    (R₁ : Fin 0 → Type*) [∀ i, CommRing (R₁ i)] [∀ i, IsArtinianRing (R₁ i)]
    [∀ i, IsLocalRing (R₁ i)] [∀ i, IsPrincipalIdealRing (R₁ i)]
    (R₂ : Fin m → Type*) [∀ j, CommRing (R₂ j)] [∀ j, IsLocalRing (R₂ j)]
    (hu : ∀ j, HasUniqueNonTrivialIdeal (R₂ j))
    (F : Fin k → Type*) [∀ t, Field (F t)] :
    primeIdealSumGraph (MixedRing R₁ R₂ F) ≃g mixedGraph0 m k where
  toFun X := ⟨mixedClass X, mixedClass_ne_bot_of_n_eq_zero hu X, mixedClass_ne_top X⟩
  invFun c :=
    repOfValidCode R₁ R₂ F (fun i ↦ i.elim0) hu c.1
      (mem_validMixedCodes_zero_iff.mpr c.2)
  left_inv X := by
    dsimp only
    by_contra hne
    have hcls : mixedClass (repOfValidCode R₁ R₂ F (fun i ↦ i.elim0) hu (mixedClass X)
        (mixedClass_mem_validMixedCodes hu X)) = mixedClass X :=
      mixedClass_repOfValidCode _ _ _ _ _ _ _
    obtain ⟨i, _⟩ := exists_pir_zero_of_mixedClass_eq_of_ne hu hcls hne
    exact i.elim0
  right_inv c := Subtype.ext (mixedClass_repOfValidCode _ _ _ _ _ _ _)
  map_rel_iff' {X Y} := by
    dsimp only [mixedGraph0, Equiv.coe_fn_mk]
    rw [adj_mixedRing_iff_codePrimeSum hu]
    refine and_congr ?_ Iff.rfl
    constructor
    · intro hne heq; exact hne (by subst heq; rfl)
    · intro hne heq
      apply hne
      by_contra hXY
      obtain ⟨i, _⟩ := exists_pir_zero_of_mixedClass_eq_of_ne hu (congrArg Subtype.val heq) hXY
      exact i.elim0

private def zmod4ProdZmod2Equiv :
    ZMod 4 × ZMod 2 ≃+*
      MixedRing (fun _ : Fin 0 ↦ ZMod 8) (fun _ : Fin 1 ↦ ZMod 4) (fun _ : Fin 1 ↦ ZMod 2) where
  toFun p := (Fin.elim0, fun _ ↦ p.1, fun _ ↦ p.2)
  invFun q := (q.2.1 0, q.2.2 0)
  left_inv _ := rfl
  right_inv q := Prod.ext (funext fun i ↦ i.elim0)
    (Prod.ext (funext fun j ↦ by rw [Fin.eq_zero j]) (funext fun t ↦ by rw [Fin.eq_zero t]))
  map_mul' _ _ := Prod.ext (funext fun i ↦ i.elim0) rfl
  map_add' _ _ := Prod.ext (funext fun i ↦ i.elim0) rfl

private def zmod4ProdZmod2SqEquiv :
    ZMod 4 × ZMod 2 × ZMod 2 ≃+*
      MixedRing (fun _ : Fin 0 ↦ ZMod 8) (fun _ : Fin 1 ↦ ZMod 4) (fun _ : Fin 2 ↦ ZMod 2) where
  toFun p := (Fin.elim0, fun _ ↦ p.1, fun t ↦ match t with | ⟨0, _⟩ => p.2.1 | ⟨1, _⟩ => p.2.2)
  invFun q := (q.2.1 0, q.2.2 0, q.2.2 1)
  left_inv _ := rfl
  right_inv q := Prod.ext (funext fun i ↦ i.elim0)
    (Prod.ext (funext fun j ↦ by rw [Fin.eq_zero j])
      (funext fun t ↦ by fin_cases t <;> rfl))
  map_mul' _ _ := Prod.ext (funext fun i ↦ i.elim0)
    (Prod.ext rfl (funext fun t ↦ by fin_cases t <;> rfl))
  map_add' _ _ := Prod.ext (funext fun i ↦ i.elim0)
    (Prod.ext rfl (funext fun t ↦ by fin_cases t <;> rfl))

private lemma mixedGraph0_1_1_metricDim : (mixedGraph0 1 1).metricDim = 2 := by
  let mkV : Fin 3 → Bool → MixedCode 0 1 1 := fun a b ↦ (Fin.elim0, fun _ ↦ a, fun _ ↦ b)
  let v01 : MixedVert0 1 1 := ⟨mkV 0 true,
    fun h ↦ by
      have := congrFun (congrArg (fun x ↦ x.2.2) (h.trans (botMixedCode_def 0 1 1))) 0
      simp [mkV] at this,
    fun h ↦ by
      have := congrFun (congrArg (fun x ↦ x.2.1) (h.trans (topMixedCode_def 0 1 1))) 0
      simp [mkV] at this⟩
  let v11 : MixedVert0 1 1 := ⟨mkV 1 true,
    fun h ↦ by
      have := congrFun (congrArg (fun x ↦ x.2.1) (h.trans (botMixedCode_def 0 1 1))) 0
      simp [mkV] at this,
    fun h ↦ by
      have := congrFun (congrArg (fun x ↦ x.2.1) (h.trans (topMixedCode_def 0 1 1))) 0
      simp [mkV] at this⟩
  let v10 : MixedVert0 1 1 := ⟨mkV 1 false,
    fun h ↦ by
      have := congrFun (congrArg (fun x ↦ x.2.1) (h.trans (botMixedCode_def 0 1 1))) 0
      simp [mkV] at this,
    fun h ↦ by
      have := congrFun (congrArg (fun x ↦ x.2.2) (h.trans (topMixedCode_def 0 1 1))) 0
      simp [mkV] at this⟩
  let v20 : MixedVert0 1 1 := ⟨mkV 2 false,
    fun h ↦ by
      have := congrFun (congrArg (fun x ↦ x.2.1) (h.trans (botMixedCode_def 0 1 1))) 0
      simp [mkV] at this,
    fun h ↦ by
      have := congrFun (congrArg (fun x ↦ x.2.2) (h.trans (topMixedCode_def 0 1 1))) 0
      simp [mkV] at this⟩
  have hall : ∀ x : MixedVert0 1 1, x = v01 ∨ x = v11 ∨ x = v10 ∨ x = v20 := by
    intro x
    have hx_eq : x.1 = mkV (x.1.2.1 0) (x.1.2.2 0) :=
      Prod.ext (funext fun i ↦ i.elim0)
        (Prod.ext (funext fun j ↦ by rw [Fin.eq_zero j])
          (funext fun t ↦ by rw [Fin.eq_zero t]))
    rcases fin3_cases_mixed (x.1.2.1 0) with ha | ha | ha <;>
    cases hb : x.1.2.2 0
    · exfalso
      apply x.2.1
      rw [hx_eq, ha, hb]
      exact Prod.ext (funext fun i ↦ i.elim0) rfl
    · left; apply Subtype.ext; rw [hx_eq, ha, hb]
    · right; right; left; apply Subtype.ext; rw [hx_eq, ha, hb]
    · right; left; apply Subtype.ext; rw [hx_eq, ha, hb]
    · right; right; right; apply Subtype.ext; rw [hx_eq, ha, hb]
    · exfalso
      apply x.2.2
      rw [hx_eq, ha, hb]
      exact Prod.ext (funext fun i ↦ i.elim0) rfl
  have hadj_01_11 : (mixedGraph0 1 1).Adj v01 v11 :=
    ⟨fun h ↦ by
        have := congrFun (congrArg (fun x ↦ x.2.1) (congrArg Subtype.val h)) 0
        simp [v01, v11, mkV] at this,
      Or.inr (Or.inl ⟨fun i ↦ i.elim0,
        ⟨0, rfl, fun j hj ↦ (hj (Fin.eq_zero j)).elim⟩, fun _ ↦ rfl⟩)⟩
  have hadj_01_10 : (mixedGraph0 1 1).Adj v01 v10 :=
    ⟨fun h ↦ by
        have := congrFun (congrArg (fun x ↦ x.2.1) (congrArg Subtype.val h)) 0
        simp [v01, v10, mkV] at this,
      Or.inr (Or.inl ⟨fun i ↦ i.elim0,
        ⟨0, rfl, fun j hj ↦ (hj (Fin.eq_zero j)).elim⟩, fun _ ↦ rfl⟩)⟩
  have hadj_11_10 : (mixedGraph0 1 1).Adj v11 v10 :=
    ⟨fun h ↦ by
        have := congrFun (congrArg (fun x ↦ x.2.2) (congrArg Subtype.val h)) 0
        simp [v11, v10, mkV] at this,
      Or.inr (Or.inl ⟨fun i ↦ i.elim0,
        ⟨0, rfl, fun j hj ↦ (hj (Fin.eq_zero j)).elim⟩, fun _ ↦ rfl⟩)⟩
  have hadj_20_10 : (mixedGraph0 1 1).Adj v20 v10 :=
    ⟨fun h ↦ by
        have := congrFun (congrArg (fun x ↦ x.2.1) (congrArg Subtype.val h)) 0
        simp [v20, v10, mkV] at this,
      Or.inr (Or.inr ⟨fun i ↦ i.elim0, fun _ ↦ rfl,
        ⟨0, ⟨rfl, rfl⟩, fun t ht ↦ (ht (Fin.eq_zero t)).elim⟩⟩)⟩
  have hnadj_20_11 : ¬ (mixedGraph0 1 1).Adj v20 v11 := by
    rintro ⟨_, ⟨⟨i, _⟩, _⟩ | ⟨_, ⟨j, hj, _⟩, _⟩ | ⟨_, _, ⟨t, ⟨_, ht2⟩, _⟩⟩⟩
    · exact Fin.elim0 i
    · simp [v20, v11, mkV] at hj
    · simp [v11, mkV] at ht2
  have hnadj_20_01 : ¬ (mixedGraph0 1 1).Adj v20 v01 := by
    rintro ⟨_, ⟨⟨i, _⟩, _⟩ | ⟨_, ⟨j, hj, _⟩, _⟩ | ⟨_, _, ⟨t, ⟨_, ht2⟩, _⟩⟩⟩
    · exact Fin.elim0 i
    · simp [v20, v01, mkV] at hj
    · simp [v01, mkV] at ht2
  have hle : (mixedGraph0 1 1).metricDim ≤ 2 := by
    let W : Finset (MixedVert0 1 1) := {v01, v20}
    have hgen : (mixedGraph0 1 1).IsMetricGenerator (W : Set _) := by
      rw [SimpleGraph.isMetricGenerator_iff]
      intro x y hxy
      by_cases hxW : x ∈ W
      · have h0 := hxy x hxW
        rw [SimpleGraph.edist_self] at h0
        exact edist_eq_zero_iff.mp h0.symm
      by_cases hyW : y ∈ W
      · have h0 := hxy y hyW
        rw [SimpleGraph.edist_self] at h0
        exact (edist_eq_zero_iff.mp h0).symm
      have hx2 : x = v11 ∨ x = v10 := by
        rcases hall x with rfl | rfl | rfl | rfl <;> simp [W] at hxW ⊢
      have hy2 : y = v11 ∨ y = v10 := by
        rcases hall y with rfl | rfl | rfl | rfl <;> simp [W] at hyW ⊢
      have hw := hxy v20 (by simp [W])
      have hd1 : (mixedGraph0 1 1).edist v20 v10 = 1 := (edist_eq_one_iff_adj _).mpr hadj_20_10
      have hd_ne : (mixedGraph0 1 1).edist v20 v11 ≠ 1 :=
        fun h ↦ hnadj_20_11 ((edist_eq_one_iff_adj _).mp h)
      rcases hx2 with rfl | rfl <;> rcases hy2 with rfl | rfl
      · rfl
      · exact (hd_ne (hw.trans hd1)).elim
      · exact (hd_ne (hw.symm.trans hd1)).elim
      · rfl
    exact (SimpleGraph.metricDim_le_of_isMetricGenerator hgen).trans Finset.card_le_two
  have hge : 2 ≤ (mixedGraph0 1 1).metricDim := by
    obtain ⟨S, hScard, hS⟩ := (mixedGraph0 1 1).exists_finset_card_eq_metricDim
    rw [← hScard]
    by_contra hlt
    have hnt : Nontrivial (MixedVert0 1 1) := ⟨⟨v01, v11, hadj_01_11.ne⟩⟩
    have hge1 : 1 ≤ S.card :=
      hScard ▸ SimpleGraph.one_le_metricDim_of_nontrivial (mixedGraph0 1 1)
    have hcard1 : S.card = 1 := by omega
    obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hcard1
    have hres := ((mixedGraph0 1 1).isMetricGenerator_iff (({w} : Finset _) : Set _)).mp hS
    rcases hall w with rfl | rfl | rfl | rfl
    · exact hadj_11_10.ne (hres (x := v11) (y := v10) fun z hz ↦ by
        rw [Finset.mem_singleton.mp hz, (edist_eq_one_iff_adj _).mpr hadj_01_11,
          (edist_eq_one_iff_adj _).mpr hadj_01_10])
    · exact hadj_01_10.ne (hres (x := v01) (y := v10) fun z hz ↦ by
        rw [Finset.mem_singleton.mp hz, (edist_eq_one_iff_adj _).mpr hadj_01_11.symm,
          (edist_eq_one_iff_adj _).mpr hadj_11_10])
    · exact hadj_01_11.ne (hres (x := v01) (y := v11) fun z hz ↦ by
        rw [Finset.mem_singleton.mp hz, (edist_eq_one_iff_adj _).mpr hadj_01_10.symm,
          (edist_eq_one_iff_adj _).mpr hadj_11_10.symm])
    · have hd01 : (mixedGraph0 1 1).edist v20 v01 = 2 :=
        edist_eq_two_of_not_adj _ (fun h ↦ by
          have := congrFun (congrArg (fun x ↦ x.2.1) (congrArg Subtype.val h)) 0
          simp [v20, v01, mkV] at this) hnadj_20_01
          (edist_le_two_of_exists_adj _ hadj_20_10 hadj_01_10.symm)
      have hd11 : (mixedGraph0 1 1).edist v20 v11 = 2 :=
        edist_eq_two_of_not_adj _ (fun h ↦ by
          have := congrFun (congrArg (fun x ↦ x.2.1) (congrArg Subtype.val h)) 0
          simp [v20, v11, mkV] at this) hnadj_20_11
          (edist_le_two_of_exists_adj _ hadj_20_10 hadj_11_10.symm)
      exact hadj_01_11.ne (hres (x := v01) (y := v11) fun z hz ↦ by
        rw [Finset.mem_singleton.mp hz, hd01, hd11])
  omega

/-- **Example 3.2(1)** (`main.tex:586-612`): For `R = ZMod 4 × ZMod 2` (`n = 0, m = 1, k = 1`),
`dim_M(PIS(R)) = 2`, whereas the formula of Corollary 3.2 evaluates to `3`, demonstrating that
the condition `m, k ∉ {1, 2, 3}` cannot be dropped. -/
theorem example_3_2_part1 :
    (primeIdealSumGraph (ZMod 4 × ZMod 2)).metricDim = 2 ∧
      ((primeIdealSumGraph (ZMod 4 × ZMod 2)).metricDim : ℤ) ≠
        (Nat.card (NonTrivialIdeal (ZMod 4 × ZMod 2)) : ℤ) -
          3 ^ (0 + 1) * 2 ^ 1 + 2 * 1 + 1 + 2 := by
  let iso := mixedGraph0Iso (fun _ : Fin 0 ↦ ZMod 8)
    (fun _ : Fin 1 ↦ ZMod 4) (fun _ ↦ hasUniqueNonTrivialIdeal_zmod4)
    (fun _ : Fin 1 ↦ ZMod 2)
  have hdim : (primeIdealSumGraph (ZMod 4 × ZMod 2)).metricDim = 2 := by
    rw [metricDim_primeIdealSumGraph_congr zmod4ProdZmod2Equiv, iso.metricDim_eq]
    exact mixedGraph0_1_1_metricDim
  have hcard : Nat.card (NonTrivialIdeal (ZMod 4 × ZMod 2)) = 4 := by
    rw [card_nonTrivialIdeal_congr zmod4ProdZmod2Equiv,
      card_nonTrivialIdeal_mixedRing_zero (by decide) (fun i ↦ Fin.elim0 i)
        (fun _ ↦ hasUniqueNonTrivialIdeal_zmod4)]
    norm_num
  refine ⟨hdim, ?_⟩
  rw [hdim, hcard]
  norm_num

/-- **Example 3.2(2)** (`main.tex:618-636`): For `R = ZMod 4 × ZMod 2 × ZMod 2`
(`n = 0, m = 1, k = 2`), `dim_M(PIS(R)) = 3` (witnessed by the 3-element resolving set
`W = {(0, ZMod 2, ZMod 2), (ZMod 4, 0, ZMod 2), (ZMod 4, ZMod 2, 0)}`), whereas the formula of
Corollary 3.2 evaluates to `4`. -/
theorem example_3_2_part2 :
    (primeIdealSumGraph (ZMod 4 × ZMod 2 × ZMod 2)).metricDim = 3 ∧
      ((primeIdealSumGraph (ZMod 4 × ZMod 2 × ZMod 2)).metricDim : ℤ) ≠
        (Nat.card (NonTrivialIdeal (ZMod 4 × ZMod 2 × ZMod 2)) : ℤ) -
          3 ^ (0 + 1) * 2 ^ 2 + 2 * 1 + 2 + 2 := by
  let M := MixedRing (fun _ : Fin 0 ↦ ZMod 8) (fun _ : Fin 1 ↦ ZMod 4) (fun _ : Fin 2 ↦ ZMod 2)
  let iso := mixedGraph0Iso (fun _ : Fin 0 ↦ ZMod 8)
    (fun _ : Fin 1 ↦ ZMod 4) (fun _ ↦ hasUniqueNonTrivialIdeal_zmod4)
    (fun _ : Fin 2 ↦ ZMod 2)
  have hcard : Nat.card (NonTrivialIdeal (ZMod 4 × ZMod 2 × ZMod 2)) = 10 := by
    rw [card_nonTrivialIdeal_congr zmod4ProdZmod2SqEquiv,
      card_nonTrivialIdeal_mixedRing_zero (by decide) (fun i ↦ Fin.elim0 i)
        (fun _ ↦ hasUniqueNonTrivialIdeal_zmod4)]
    norm_num
  have hcardM : Nat.card (NonTrivialIdeal M) = 10 := by
    rw [← card_nonTrivialIdeal_congr zmod4ProdZmod2SqEquiv, hcard]
  have hge : 3 ≤ (primeIdealSumGraph M).metricDim := by
    classical
    have : Finite (Ideal M) := finite_ideal_mixedRing (fun _ ↦ hasUniqueNonTrivialIdeal_zmod4)
    have := Fintype.ofFinite (NonTrivialIdeal M)
    obtain ⟨S, hScard, hS⟩ := (primeIdealSumGraph M).exists_finset_card_eq_metricDim
    have hpig := card_le_two_pow_of_resolves_on (primeIdealSumGraph M)
      (U := Finset.univ \ S) (W₀ := S) disjoint_sdiff_self_left
      (fun w _ x _ ↦ edist_le_two_mixedRing (by decide) (fun i ↦ Fin.elim0 i)
        (fun _ ↦ hasUniqueNonTrivialIdeal_zmod4) w x)
      (fun x _ y _ hxy ↦ ((primeIdealSumGraph M).isMetricGenerator_iff (S : Set _)).mp hS
        fun w hw ↦ hxy w hw)
    have hV10 : Fintype.card (NonTrivialIdeal M) = 10 := by
      rwa [Nat.card_eq_fintype_card] at hcardM
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hV10, hScard] at hpig
    by_contra hlt
    have hle2 : (primeIdealSumGraph M).metricDim ≤ 2 := by omega
    have hpow : 2 ^ (primeIdealSumGraph M).metricDim ≤ 4 :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) hle2).trans (by decide)
    omega
  -- Upper bound `metricDim ≤ 3` via `W = {b0Code 0 2 0, dCode 0 1 0, dCode 0 1 1}`
  have hle : (mixedGraph0 1 2).metricDim ≤ 3 := by
    let w0 : MixedVert0 1 2 :=
      ⟨b0Code 0 2 0, mem_validMixedCodes_zero_iff.mp (b0Code_mem_valid (by decide) 0)⟩
    let w1 : MixedVert0 1 2 :=
      ⟨dCode 0 1 0, mem_validMixedCodes_zero_iff.mp (dCode_mem_valid (by decide) 0)⟩
    let w2 : MixedVert0 1 2 :=
      ⟨dCode 0 1 1, mem_validMixedCodes_zero_iff.mp (dCode_mem_valid (by decide) 1)⟩
    let W : Finset (MixedVert0 1 2) := {w0, w1, w2}
    have hgen : (mixedGraph0 1 2).IsMetricGenerator (W : Set _) := by
      rw [SimpleGraph.isMetricGenerator_iff]
      intro x y hxy
      by_cases hxW : x ∈ W
      · have h0 := hxy x hxW
        rw [SimpleGraph.edist_self] at h0
        exact edist_eq_zero_iff.mp h0.symm
      by_cases hyW : y ∈ W
      · have h0 := hxy y hyW
        rw [SimpleGraph.edist_self] at h0
        exact (edist_eq_zero_iff.mp h0).symm
      have hadj_eq :
          ∀ w ∈ W, (mixedGraph0 1 2).Adj w x ↔ (mixedGraph0 1 2).Adj w y := fun w hw ↦ by
        rw [← edist_eq_one_iff_adj, ← edist_eq_one_iff_adj, hxy w hw]
      have hw0W : w0 ∈ W := by simp [W]
      have hw1W : w1 ∈ W := by simp [W]
      have hw2W : w2 ∈ W := by simp [W]
      have hne0x : w0 ≠ x := fun h ↦ hxW (h ▸ hw0W)
      have hne0y : w0 ≠ y := fun h ↦ hyW (h ▸ hw0W)
      have hne1x : w1 ≠ x := fun h ↦ hxW (h ▸ hw1W)
      have hne1y : w1 ≠ y := fun h ↦ hyW (h ▸ hw1W)
      have hne2x : w2 ≠ x := fun h ↦ hxW (h ▸ hw2W)
      have hne2y : w2 ≠ y := fun h ↦ hyW (h ▸ hw2W)
      have hc1 : x.1.2.1 0 = 1 ↔ y.1.2.1 0 = 1 := by
        simpa [mixedGraph0, hne0x, hne0y, w0, codePrimeSum_b0Code_iff] using hadj_eq w0 hw0W
      have hf0 : x.1.2.2 0 = false ↔ y.1.2.2 0 = false := by
        simpa [mixedGraph0, hne1x, hne1y, w1, codePrimeSum_dCode_iff] using hadj_eq w1 hw1W
      have hf1 : x.1.2.2 1 = false ↔ y.1.2.2 1 = false := by
        simpa [mixedGraph0, hne2x, hne2y, w2, codePrimeSum_dCode_iff] using hadj_eq w2 hw2W
      have h3_eq : x.1.2.2 = y.1.2.2 := by
        funext t
        fin_cases t <;> dsimp only
        · cases hx0 : x.1.2.2 0 <;> cases hy0 : y.1.2.2 0
          · exact hx0.trans hy0.symm
          · exact (Bool.false_ne_true ((hf0.mp hx0).symm.trans hy0)).elim
          · exact (Bool.false_ne_true ((hf0.mpr hy0).symm.trans hx0)).elim
          · exact hx0.trans hy0.symm
        · cases hx1 : x.1.2.2 1 <;> cases hy1 : y.1.2.2 1
          · exact hx1.trans hy1.symm
          · exact (Bool.false_ne_true ((hf1.mp hx1).symm.trans hy1)).elim
          · exact (Bool.false_ne_true ((hf1.mpr hy1).symm.trans hx1)).elim
          · exact hx1.trans hy1.symm
      have hno_02 : ∀ u v : MixedVert0 1 2, u ∉ W → v ∉ W → u.1.2.2 = v.1.2.2 →
          u.1.2.1 0 = 0 → v.1.2.1 0 = 2 → False := by
        intro u v _ hvW huv hu0 hv2
        have hmk : ∀ z : MixedVert0 1 2,
            z.1 = (Fin.elim0, fun _ ↦ z.1.2.1 0, z.1.2.2) := fun z ↦
          Prod.ext (funext fun i ↦ i.elim0)
            (Prod.ext (funext fun j ↦ by rw [Fin.eq_zero j]) rfl)
        cases hb0 : v.1.2.2 0 <;> cases hb1 : v.1.2.2 1
        · apply u.2.1
          rw [hmk u, hu0, huv]
          refine Eq.trans ?_ (botMixedCode_def 0 1 2).symm
          refine Prod.ext (funext fun i ↦ i.elim0) (Prod.ext rfl (funext fun t ↦ ?_))
          fin_cases t <;> simp [hb0, hb1]
        · apply hvW
          have hv_eq : v = w1 := Subtype.ext <| by
            simp only [w1]
            rw [hmk v, hv2, dCode_def]
            refine Prod.ext (funext fun i ↦ i.elim0) (Prod.ext rfl (funext fun t ↦ ?_))
            fin_cases t <;> simp [hb0, hb1]
          exact hv_eq ▸ hw1W
        · apply hvW
          have hv_eq : v = w2 := Subtype.ext <| by
            simp only [w2]
            rw [hmk v, hv2, dCode_def]
            refine Prod.ext (funext fun i ↦ i.elim0) (Prod.ext rfl (funext fun t ↦ ?_))
            fin_cases t <;> simp [hb0, hb1]
          exact hv_eq ▸ hw2W
        · apply v.2.2
          rw [hmk v, hv2]
          refine Eq.trans ?_ (topMixedCode_def 0 1 2).symm
          refine Prod.ext (funext fun i ↦ i.elim0) (Prod.ext rfl (funext fun t ↦ ?_))
          fin_cases t <;> simp [hb0, hb1]
      have h2_eq : x.1.2.1 0 = y.1.2.1 0 := by
        rcases fin3_cases_mixed (x.1.2.1 0) with hx' | hx' | hx' <;>
        rcases fin3_cases_mixed (y.1.2.1 0) with hy' | hy' | hy'
        · exact hx'.trans hy'.symm
        · exact absurd (hx'.symm.trans (hc1.mpr hy')) (by decide)
        · exact (hno_02 x y hxW hyW h3_eq hx' hy').elim
        · exact absurd ((hc1.mp hx').symm.trans hy') (by decide)
        · exact hx'.trans hy'.symm
        · exact absurd ((hc1.mp hx').symm.trans hy') (by decide)
        · exact (hno_02 y x hyW hxW h3_eq.symm hy' hx').elim
        · exact absurd (hx'.symm.trans (hc1.mpr hy')) (by decide)
        · exact hx'.trans hy'.symm
      exact Subtype.ext (Prod.ext (funext fun i ↦ i.elim0)
        (Prod.ext (funext fun j ↦ by rw [Fin.eq_zero j]; exact h2_eq) h3_eq))
    have hW_card : W.card ≤ 3 :=
      (Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
    exact (SimpleGraph.metricDim_le_of_isMetricGenerator hgen).trans hW_card
  have hdim : (primeIdealSumGraph (ZMod 4 × ZMod 2 × ZMod 2)).metricDim = 3 := by
    rw [metricDim_primeIdealSumGraph_congr zmod4ProdZmod2SqEquiv]
    exact le_antisymm (iso.metricDim_eq.trans_le hle) hge
  refine ⟨hdim, ?_⟩
  rw [hdim, hcard]
  norm_num

end Example32

end

end Papers.arxiv_2303_05931
