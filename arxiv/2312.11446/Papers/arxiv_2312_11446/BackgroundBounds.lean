module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wallace Peaslee, Attila Sali, Jun Yan, "An
   intermediate case of exponential multivalued forbidden matrix configuration",
   arXiv:2312.11446, https://arxiv.org/abs/2312.11446. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2312_11446.ForbiddenMatrix

import PaperLib.Combinatorics.SetFamily.Trace
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Background Forbidden Configuration Bounds

This module formalizes the classical background results cited in Section 1 of Wallace Peaslee,
Attila Sali, and Jun Yan, *An intermediate case of exponential multivalued forbidden matrix
configuration* (`arXiv:2312.11446v1`):

- **Sauer–Shelah–Perles theorem (Theorem 1.1)**: `forb_completeMatrix` for `completeMatrix k`
  (`K_k`), proved using `PaperLib.Combinatorics.SetFamily.Trace`.
- **Füredi–Sali dichotomy theorem (Theorem 1.2)**: `forbFamily_dichotomy`, characterizing when a
  family `ℱ` of `r`-matrices has polynomial vs exponential forbidden number.
- **Exact `(0,1)` forbidden number for `M`**: `forb_targetM_two_le`
  (`2 * forb m 2 targetM ≤ 3 * m + 2`) and `forb_targetM_two_eq`
  (`forb m 2 targetM = 3 * m / 2 + 1`).

## Source correspondence

From `mainr_3.tex` (`arXiv:2312.11446v1`):

- Theorem 1.1: `completeMatrix`, `forb_completeMatrix`.
- Theorem 1.2: `IsTwoSymbolMatrix`, `completeTwoColMatrix`, `forbFamily_dichotomy`.
- Section 1 (`forb(m, M) = ⌊3m/2⌋ + 1`): `forb_targetM_two_le`, `forb_targetM_two_eq`.

## Formalization Notes

None.
-/

public section

open Finset Function

namespace Papers.arxiv_2312_11446

section Background

private noncomputable def completeEquiv (k : ℕ) : (Fin k → Fin 2) ≃ Fin (2 ^ k) :=
  Fintype.equivFinOfCardEq (by simp)

/-- The complete `k × 2^k` `(0,1)`-matrix containing every `(0,1)`-column of length `k` exactly
once. -/
noncomputable def completeMatrix (k : ℕ) : Matrix (Fin k) (Fin (2 ^ k)) (Fin 2) :=
  fun i j ↦ (completeEquiv k).symm j i

/-- `completeMatrix k` is a simple matrix. -/
theorem isSimpleMatrix_completeMatrix (k : ℕ) : IsSimpleMatrix (completeMatrix k) := by
  intro j₁ j₂ h
  apply (completeEquiv k).symm.injective
  funext i
  exact congrFun h i

/-- Every `(0,1)`-column of length `k` occurs in `completeMatrix k`. -/
theorem exists_col_completeMatrix (k : ℕ) (v : Fin k → Fin 2) :
    ∃ j : Fin (2 ^ k), (fun i ↦ completeMatrix k i j) = v :=
  ⟨completeEquiv k v, funext fun i ↦ congrFun ((completeEquiv k).symm_apply_apply v) i⟩

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by omega

private noncomputable def colToFinset {m : ℕ} (c : Fin m → Fin 2) : Finset (Fin m) :=
  Finset.univ.filter fun i ↦ c i = 1

private lemma colToFinset_injective {m : ℕ} : Function.Injective (colToFinset (m := m)) := by
  intro c₁ c₂ h; ext i
  have hi : i ∈ colToFinset c₁ ↔ i ∈ colToFinset c₂ := h ▸ Iff.rfl
  simp only [colToFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  rcases fin2_cases (c₁ i) with h1 | h1 <;> rcases fin2_cases (c₂ i) with h2 | h2 <;> simp_all

private noncomputable def finsetToCol {m : ℕ} (T : Finset (Fin m)) : Fin m → Fin 2 :=
  fun i ↦ if i ∈ T then 1 else 0

private lemma colToFinset_finsetToCol {m : ℕ} (T : Finset (Fin m)) :
    colToFinset (finsetToCol T) = T := by ext i; simp [colToFinset, finsetToCol]

/-- **Sauer–Shelah–Perles theorem**: for all `k, m : ℕ`, `forb m 2 (completeMatrix k)` equals
`∑ i ∈ Finset.range k, m.choose i`. -/
theorem forb_completeMatrix (k m : ℕ) :
    forb m 2 (completeMatrix k) = ∑ i ∈ Finset.range k, m.choose i := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Finset.range_zero, Finset.sum_empty]
    refine Nat.eq_zero_of_le_zero (forb_le_of_forall fun n ⟨_, _, hA⟩ ↦ ?_)
    by_contra hn
    have hpos : 0 < n := by omega
    exact hA ⟨⟨Fin.elim0, fun x ↦ Fin.elim0 x⟩,
      ⟨fun _ ↦ ⟨0, hpos⟩, fun _ _ _ ↦ Fin.ext (by simp)⟩,
      fun i ↦ Fin.elim0 i⟩
  · apply le_antisymm
    · refine forb_le_of_forall fun n ⟨A, hsimple, hA⟩ ↦ ?_
      let fcol : Fin n → Finset (Fin m) := fun j ↦ colToFinset fun i ↦ A i j
      let 𝒜 : Finset (Finset (Fin m)) := Finset.univ.image fcol
      have hfcol_inj : Function.Injective fcol := colToFinset_injective.comp hsimple
      have hcard : 𝒜.card = n :=
        (Finset.card_image_of_injective Finset.univ hfcol_inj).trans (Finset.card_fin n)
      have hvc : 𝒜.vcDim ≤ k - 1 := by
        rw [Finset.vcDim]; refine Finset.sup_le fun S hS ↦ ?_; by_contra hgt; push Not at hgt
        obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (show k ≤ S.card by omega)
        have hTshat : 𝒜.Shatters T := fun U hUT ↦ by
          obtain ⟨u, hu, hSu⟩ := Finset.mem_shatterer.1 hS (hUT.trans hTS)
          refine ⟨u, hu, ?_⟩
          calc
            T ∩ u = T ∩ (S ∩ u) := by rw [← Finset.inter_assoc, Finset.inter_eq_left.2 hTS]
            _ = T ∩ U := by rw [hSu]
            _ = U := Finset.inter_eq_right.2 hUT
        let isoT : T ≃ Fin k := T.equivFin.trans (Equiv.cast (congrArg Fin hTcard))
        let ρ' : Fin k ↪ Fin m := isoT.symm.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
        have hmem_col : ∀ l : Fin (2 ^ k), ∃ j : Fin n,
            ∀ r : Fin k, A (ρ' r) j = completeMatrix k r l := fun l ↦ by
          let U := (Finset.univ.filter fun r : Fin k ↦ completeMatrix k r l = 1).image ρ'
          obtain ⟨B, hB𝒜, hTB⟩ := hTshat (t := U) fun x hx ↦ by
            obtain ⟨r, _, rfl⟩ := Finset.mem_image.1 hx; exact (isoT.symm r).2
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hB𝒜
          refine ⟨j, fun r ↦ ?_⟩
          have hrT : ρ' r ∈ T := (isoT.symm r).2
          have h1 : A (ρ' r) j = 1 ↔ completeMatrix k r l = 1 := by
            have hmem : ρ' r ∈ T ∩ fcol j ↔ ρ' r ∈ U := by rw [hTB]
            simp only [Finset.mem_inter, hrT, true_and, fcol, colToFinset, Finset.mem_filter,
              Finset.mem_univ, U, Finset.mem_image] at hmem
            rw [hmem]
            exact ⟨fun ⟨r', hr', heq⟩ ↦ ρ'.injective heq ▸ hr', fun h ↦ ⟨r, h, rfl⟩⟩
          rcases fin2_cases (A (ρ' r) j) with ha | ha <;>
            rcases fin2_cases (completeMatrix k r l) with hc | hc <;> simp_all
        choose κ hκ using hmem_col
        exact hA ⟨ρ', ⟨κ, fun l₁ l₂ heq ↦ isSimpleMatrix_completeMatrix k (funext fun r ↦
          (hκ l₁ r).symm.trans ((congrArg (A (ρ' r)) heq).trans (hκ l₂ r)))⟩,
          fun r l ↦ (hκ l r).symm⟩
      have hbound := Finset.card_le_sum_vcDim 𝒜
      rw [hcard, Fintype.card_fin] at hbound
      exact hbound.trans <| (Finset.sum_le_sum_of_subset (Finset.Iic_subset_Iic.2 hvc)).trans_eq
        (by rw [← Nat.range_succ_eq_Iic, Nat.sub_add_cancel hk])
    · let 𝒜 : Finset (Finset (Fin m)) := Finset.powersetCardLe (k - 1) Finset.univ
      let S : Finset (Fin m → Fin 2) := 𝒜.image finsetToCol
      have hfinj : Function.Injective (finsetToCol (m := m)) := fun _ _ h ↦ by
        simpa [colToFinset_finsetToCol] using congrArg colToFinset h
      have hScard : S.card = ∑ i ∈ Finset.range k, m.choose i := by
        rw [Finset.card_image_of_injective _ hfinj, Finset.card_powersetCardLe,
          Finset.card_univ, Fintype.card_fin, Nat.sub_add_cancel hk]
      rw [← hScard]
      refine le_forb_of_mem ⟨isSimpleMatrix_colMatrix S, fun hc ↦ ?_⟩
      obtain ⟨ρ, κ, h⟩ := containsConfig_colMatrix_iff.1 hc
      let T : Finset (Fin m) := Finset.univ.image ρ
      have hTshat : 𝒜.Shatters T := fun U hUT ↦ by
        let v : Fin k → Fin 2 := fun r ↦ if ρ r ∈ U then 1 else 0
        obtain ⟨l, hl⟩ := exists_col_completeMatrix k v
        obtain ⟨B, hB𝒜, hB⟩ := Finset.mem_image.1 (κ l).2
        refine ⟨B, hB𝒜, Finset.ext fun x ↦ ?_⟩
        simp only [Finset.mem_inter]
        constructor
        · rintro ⟨hxT, hxB⟩
          obtain ⟨r, _, rfl⟩ := Finset.mem_image.1 hxT
          have hr1 : v r = 1 := by
            rw [← hl]; change completeMatrix k r l = 1
            rw [h r l, ← hB]; simp [finsetToCol, hxB]
          by_contra hxU
          simp [v, hxU] at hr1
        · intro hxU
          obtain ⟨r, _, rfl⟩ := Finset.mem_image.1 (hUT hxU)
          refine ⟨hUT hxU, ?_⟩
          have hr1 : finsetToCol B (ρ r) = 1 := by
            rw [hB, ← h r l]
            rw [congrFun hl r]; simp [v, hxU]
          by_contra hxB
          rw [finsetToCol, ite_eq_right_iff.mpr (fun hB' ↦ (hxB hB').elim)] at hr1
          exact absurd hr1 (by decide)
      have hle := hTshat.card_le_vcDim
      rw [Finset.vcDim_powersetCardLe, Finset.card_image_of_injective _ ρ.injective,
        Finset.card_fin] at hle
      omega

/-- A matrix `F` is an `(i, j)`-matrix if every entry of `F` equals `i` or `j`. -/
@[expose] def IsTwoSymbolMatrix {p q r : ℕ} (i j : Fin r)
    (F : Matrix (Fin p) (Fin q) (Fin r)) : Prop :=
  ∀ a b, F a b = i ∨ F a b = j

/-- The complete `k × 2^k` `(i, j)`-matrix with entries `i` and `j`. -/
noncomputable def completeTwoColMatrix {r : ℕ} (i j : Fin r) (k : ℕ) :
    Matrix (Fin k) (Fin (2 ^ k)) (Fin r) :=
  (completeMatrix k).map fun x ↦ if x = 0 then i else j

private def ShattersPair {m r : ℕ} (S : Finset (Fin m → Fin r)) (i j : Fin r)
    (T : Finset (Fin m)) : Prop :=
  ∀ f : ↥T → Bool, ∃ c ∈ S, ∀ x : ↥T, c x.1 = if f x then i else j

private lemma shattersPair_of_containsConfig_twoCol {p q r m : ℕ} {i j : Fin r} (hij : i ≠ j)
    {F : Matrix (Fin p) (Fin q) (Fin r)} (hF : IsTwoSymbolMatrix i j F)
    {S : Finset (Fin m → Fin r)} {T : Finset (Fin m)} (hTcard : T.card = p + q)
    (hshat : ShattersPair S i j T) :
    ContainsConfig F (colMatrix S) := by
  let iso : Fin (p + q) ≃ T := (T.equivFin.trans (Equiv.cast (congrArg Fin hTcard))).symm
  have hcol : ∀ b : Fin q, ∃ c ∈ S, (∀ a : Fin p, c (iso (Fin.castAdd q a)).1 = F a b) ∧
      (∀ l : Fin q, c (iso (Fin.natAdd p l)).1 = if l = b then i else j) := by
    intro b
    let f : ↥T → Bool := fun x ↦
      Fin.addCases (fun a ↦ decide (F a b = i)) (fun l ↦ decide (l = b)) (iso.symm x)
    obtain ⟨c, hcS, hc⟩ := hshat f
    refine ⟨c, hcS, fun a ↦ ?_, fun l ↦ ?_⟩
    · have ha := hc (iso (Fin.castAdd q a))
      simp only [f, Equiv.symm_apply_apply, Fin.addCases_left] at ha
      rw [ha]; rcases hF a b with h1 | h1
      · simp [h1]
      · simp [h1, hij.symm]
    · have hl := hc (iso (Fin.natAdd p l))
      simp only [f, Equiv.symm_apply_apply, Fin.addCases_right] at hl
      rw [hl]; by_cases hlb : l = b <;> simp [hlb]
  choose c hcS hcF hcInd using hcol
  have hc_inj : Function.Injective (fun b ↦ (⟨c b, hcS b⟩ : S)) := fun b₁ b₂ heq ↦ by
    have h1 := hcInd b₁ b₁; have h2 := hcInd b₂ b₁
    have hsub : c b₁ = c b₂ := congrArg Subtype.val heq
    rw [hsub] at h1
    by_contra hne
    simp only [↓reduceIte] at h1
    simp only [hne, ↓reduceIte] at h2
    exact hij (h1.symm.trans h2)
  exact containsConfig_colMatrix_iff.2 ⟨⟨fun a ↦ (iso (Fin.castAdd q a)).1,
    fun _ _ heq ↦ Fin.castAdd_injective p q (iso.injective (Subtype.ext heq))⟩,
    ⟨fun b ↦ ⟨c b, hcS b⟩, hc_inj⟩, fun a b ↦ (hcF b a).symm⟩

private def polyBound (C m d : ℕ) : ℕ :=
  ∑ t ∈ Finset.range (d + 1), m.choose t * C ^ t

private lemma polyBound_succ_succ (C m d : ℕ) :
    polyBound C (m + 1) (d + 1) = polyBound C m (d + 1) + C * polyBound C m d := by
  simp only [polyBound]
  have h1 : ∀ a (b : ℕ → ℕ),
      (∑ t ∈ Finset.range (a + 1), b t) = b 0 + ∑ t ∈ Finset.range a, b (t + 1) :=
    fun a b ↦ (Finset.sum_range_succ' b a).trans (add_comm _ _)
  rw [h1 (d + 1), h1 (d + 1), Finset.mul_sum]
  simp only [Nat.choose_zero_right, pow_zero, mul_one, Nat.choose_succ_succ, Nat.add_mul,
    Finset.sum_add_distrib, Nat.succ_eq_add_one]
  have hpow : ∑ t ∈ Finset.range (d + 1), m.choose t * C ^ (t + 1) =
      ∑ t ∈ Finset.range (d + 1), C * (m.choose t * C ^ t) :=
    Finset.sum_congr rfl fun _ _ ↦ by rw [pow_succ', mul_left_comm]
  rw [← hpow]; ring

private lemma card_colSet_avoid_shattersPair_zero {m r : ℕ} (k : Fin r × Fin r → ℕ)
    (hd0 : (∑ p ∈ Finset.univ.filter (fun p : Fin r × Fin r ↦ p.1 < p.2), k p) = 0)
    (S : Finset (Fin m → Fin r))
    (hS : ∀ i j : Fin r, i < j → ∀ T : Finset (Fin m), T.card = k (i, j) + 1 →
      ¬ ShattersPair S i j T) :
    S.card ≤ polyBound (r ^ 2) m 0 := by
  have hS1 : S.card ≤ 1 := by
    by_contra hgt; push Not at hgt
    obtain ⟨c₁, hc₁, c₂, hc₂, hne⟩ := Finset.one_lt_card.1 hgt
    obtain ⟨a, ha⟩ : ∃ a : Fin m, c₁ a ≠ c₂ a := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    have hk0 : ∀ i j : Fin r, i < j → k (i, j) = 0 := fun i j hij ↦ Nat.eq_zero_of_le_zero <|
      hd0 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_filter.2 ⟨Finset.mem_univ (i, j), hij⟩)
    have hsh : ∀ {i j : Fin r} (u v : Fin m → Fin r), u ∈ S → v ∈ S → u a = i → v a = j →
        ShattersPair S i j {a} := fun u v hu hv hui hvj f ↦ by
      cases hfa : f ⟨a, Finset.mem_singleton_self a⟩
      · refine ⟨v, hv, ?_⟩
        rintro ⟨x', hx'⟩; rw [Finset.mem_singleton] at hx'; subst hx'; simp [hvj, hfa]
      · refine ⟨u, hu, ?_⟩
        rintro ⟨x', hx'⟩; rw [Finset.mem_singleton] at hx'; subst hx'; simp [hui, hfa]
    rcases lt_or_gt_of_ne ha with hlt | hgt'
    · exact hS _ _ hlt {a} (by simp [hk0 _ _ hlt]) (hsh c₁ c₂ hc₁ hc₂ rfl rfl)
    · exact hS _ _ hgt' {a} (by simp [hk0 _ _ hgt']) (hsh c₂ c₁ hc₂ hc₁ rfl rfl)
  simpa [polyBound] using hS1

private lemma card_colSet_avoid_shattersPair_le :
    ∀ (N m r : ℕ) (k : Fin r × Fin r → ℕ),
      (∑ p ∈ Finset.univ.filter (fun p : Fin r × Fin r ↦ p.1 < p.2), k p) ≤ N →
      ∀ (S : Finset (Fin m → Fin r)),
        (∀ i j : Fin r, i < j → ∀ T : Finset (Fin m), T.card = k (i, j) + 1 →
          ¬ ShattersPair S i j T) →
        S.card ≤ polyBound (r ^ 2) m
          (∑ p ∈ Finset.univ.filter (fun p : Fin r × Fin r ↦ p.1 < p.2), k p) := by
  intro N
  induction N with
  | zero =>
    intro m r k hk_sum S hS
    have hd0 := Nat.eq_zero_of_le_zero hk_sum
    rw [hd0]
    exact card_colSet_avoid_shattersPair_zero k hd0 S hS
  | succ N ih =>
    intro m
    induction m with
    | zero =>
      intro r k _ S _
      calc
        S.card ≤ Fintype.card (Fin 0 → Fin r) := Finset.card_le_univ S
        _ = 1 := by simp
        _ ≤ polyBound (r ^ 2) 0
            (∑ p ∈ Finset.univ.filter (fun p : Fin r × Fin r ↦ p.1 < p.2), k p) := by
          rw [polyBound, Finset.sum_range_succ']; simp
    | succ m ihm =>
      intro r k hk_sum S hS
      let P : Finset (Fin r × Fin r) := Finset.univ.filter fun p ↦ p.1 < p.2
      set d := ∑ p ∈ P, k p
      rcases Nat.eq_zero_or_pos d with hd0 | hdpos
      · rw [hd0]; exact card_colSet_avoid_shattersPair_zero k hd0 S hS
      · let π : (Fin (m + 1) → Fin r) → (Fin m → Fin r) := fun c a ↦ c a.castSucc
        let T : Finset (Fin m → Fin r) := S.image π
        have hT_avoid : ∀ i j : Fin r, i < j → ∀ R : Finset (Fin m), R.card = k (i, j) + 1 →
            ¬ ShattersPair T i j R := by
          intro i j hij R hR hshat
          apply hS i j hij (R.map ⟨Fin.castSucc, Fin.castSucc_injective m⟩) (by simpa using hR)
          intro f
          let f' : ↥R → Bool := fun x ↦ f ⟨x.1.castSucc, Finset.mem_map.2 ⟨x.1, x.2, rfl⟩⟩
          obtain ⟨u, huT, hu⟩ := hshat f'
          obtain ⟨c, hcS, rfl⟩ := Finset.mem_image.1 huT
          refine ⟨c, hcS, fun x ↦ ?_⟩
          obtain ⟨x', hx', hxeq⟩ := Finset.mem_map.1 x.2
          have hx_eq : (⟨x'.castSucc, Finset.mem_map.2 ⟨x', hx', rfl⟩⟩ :
              ↥(R.map ⟨Fin.castSucc, Fin.castSucc_injective m⟩)) = x := Subtype.ext hxeq
          have hfx := hu ⟨x', hx'⟩
          dsimp only [π, f'] at hfx
          have hlhs : c x.1 = c x'.castSucc := congrArg c hxeq.symm
          have hrhs : f x = f ⟨x'.castSucc, Finset.mem_map.2 ⟨x', hx', rfl⟩⟩ :=
            congrArg f hx_eq.symm
          rw [hlhs, hrhs]
          exact hfx
        have hT_card : T.card ≤ polyBound (r ^ 2) m d := ihm r k hk_sum T hT_avoid
        let B : Fin r → Fin r → Finset (Fin m → Fin r) := fun i j ↦
          T.filter fun u ↦ Fin.snoc u i ∈ S ∧ Fin.snoc u j ∈ S
        have hB_card : ∀ p ∈ P, (B p.1 p.2).card ≤ polyBound (r ^ 2) m (d - 1) := by
          rintro ⟨i, j⟩ hpP
          have hij : i < j := (Finset.mem_filter.1 hpP).2
          by_cases hkij : k (i, j) = 0
          · have hB0 : B i j = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun u hu ↦ by
              rw [Finset.mem_filter] at hu
              apply hS i j hij {Fin.last m} (by simp [hkij])
              intro f
              cases hf : f ⟨Fin.last m, Finset.mem_singleton_self _⟩
              · refine ⟨Fin.snoc u j, hu.2.2, ?_⟩
                rintro ⟨x, hx⟩; rw [Finset.mem_singleton] at hx; subst hx; simp [hf]
              · refine ⟨Fin.snoc u i, hu.2.1, ?_⟩
                rintro ⟨x, hx⟩; rw [Finset.mem_singleton] at hx; subst hx; simp [hf]
            simp [hB0]
          · have hkij_pos : 0 < k (i, j) := Nat.pos_of_ne_zero hkij
            let k' : Fin r × Fin r → ℕ := Function.update k (i, j) (k (i, j) - 1)
            have hd' : (∑ p ∈ P, k' p) = d - 1 := by
              have h1 := Finset.add_sum_erase P k' hpP
              have h2 := Finset.add_sum_erase P k hpP
              have hcongr : ∑ p ∈ P.erase (i, j), k' p = ∑ p ∈ P.erase (i, j), k p :=
                Finset.sum_congr rfl fun p hp ↦ Function.update_of_ne (Finset.mem_erase.1 hp).1 _ k
              have hkself : k' (i, j) = k (i, j) - 1 := Function.update_self (i, j) _ k
              have hddef : ∑ p ∈ P, k p = d := rfl
              omega
            have hB_avoid : ∀ i' j' : Fin r, i' < j' → ∀ R : Finset (Fin m),
                R.card = k' (i', j') + 1 → ¬ ShattersPair (B i j) i' j' R := by
              intro i' j' hij' R hR hshat
              by_cases heq : (i', j') = (i, j)
              · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
                have hk' : k' (i', j') + 1 = k (i', j') := by simp [k', Nat.sub_add_cancel hkij_pos]
                rw [hk'] at hR
                let R' := insert (Fin.last m) (R.map ⟨Fin.castSucc, Fin.castSucc_injective m⟩)
                have hnot : Fin.last m ∉ R.map ⟨Fin.castSucc, Fin.castSucc_injective m⟩ := by
                  intro hm; obtain ⟨x, _, hx⟩ := Finset.mem_map.1 hm
                  exact absurd hx (Fin.castSucc_ne_last x)
                apply hS i' j' hij' R' (by rw [Finset.card_insert_of_notMem hnot,
                  Finset.card_map, hR])
                intro f
                let f' : ↥R → Bool := fun x ↦
                  f ⟨x.1.castSucc, Finset.mem_insert_of_mem (Finset.mem_map.2 ⟨x.1, x.2, rfl⟩)⟩
                obtain ⟨u, huB, hu⟩ := hshat f'
                have huB' := Finset.mem_filter.1 huB
                by_cases hfl : f ⟨Fin.last m, Finset.mem_insert_self _ _⟩ = true
                · refine ⟨Fin.snoc u i', huB'.2.1, ?_⟩
                  rintro ⟨x, hx⟩
                  rcases Finset.mem_insert.1 hx with rfl | hxR
                  · simp [hfl]
                  · obtain ⟨x', hx', rfl⟩ := Finset.mem_map.1 hxR
                    simpa [f', Fin.snoc_castSucc] using hu ⟨x', hx'⟩
                · have hfl' : f ⟨Fin.last m, Finset.mem_insert_self _ _⟩ = false :=
                    Bool.eq_false_iff.2 hfl
                  refine ⟨Fin.snoc u j', huB'.2.2, ?_⟩
                  rintro ⟨x, hx⟩
                  rcases Finset.mem_insert.1 hx with rfl | hxR
                  · simp [hfl']
                  · obtain ⟨x', hx', rfl⟩ := Finset.mem_map.1 hxR
                    simpa [f', Fin.snoc_castSucc] using hu ⟨x', hx'⟩
              · rw [show k' (i', j') = k (i', j') from Function.update_of_ne heq _ k] at hR
                exact hT_avoid i' j' hij' R hR fun f ↦
                  let ⟨u, hu, huf⟩ := hshat f; ⟨u, (Finset.mem_filter.1 hu).1, huf⟩
            have hres := ih m r k' (by change ∑ p ∈ P, k' p ≤ N; omega) (B i j) hB_avoid
            change (B i j).card ≤ polyBound (r ^ 2) m (∑ p ∈ P, k' p) at hres
            rwa [hd'] at hres
        have hS_bound : S.card ≤ T.card + ∑ p ∈ P, (B p.1 p.2).card := by
          have hfib : S.card = ∑ u ∈ T, (S.filter fun c ↦ π c = u).card :=
            Finset.card_eq_sum_card_fiberwise fun _ hc ↦ Finset.mem_image_of_mem _ hc
          have hfiber_bound : ∀ u ∈ T, (S.filter fun c ↦ π c = u).card ≤
              1 + (P.filter fun p ↦ u ∈ B p.1 p.2).card := by
            intro u hu
            let F := Finset.univ.filter fun a : Fin r ↦ Fin.snoc u a ∈ S
            have hFcard : (S.filter fun c ↦ π c = u).card = F.card := by
              refine Finset.card_bij (fun c _ ↦ c (Fin.last m))
                (fun c hc ↦ by
                  rw [Finset.mem_filter] at hc
                  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
                  convert hc.1 using 1
                  funext x
                  induction x using Fin.lastCases with
                  | last => simp
                  | cast x => rw [Fin.snoc_castSucc]; exact (congrFun hc.2 x).symm)
                (fun c₁ hc₁ c₂ hc₂ heq ↦ by
                  rw [Finset.mem_filter] at hc₁ hc₂
                  funext x
                  induction x using Fin.lastCases with
                  | last => exact heq
                  | cast x => exact (congrFun hc₁.2 x).trans (congrFun hc₂.2 x).symm)
                (fun a ha ↦ by
                  rw [Finset.mem_filter] at ha
                  exact ⟨Fin.snoc u a, Finset.mem_filter.2 ⟨ha.2,
                    by funext x; simp [π]⟩, by simp⟩)
            have hFne : F.Nonempty := by
              obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hu
              exact ⟨c (Fin.last m), Finset.mem_filter.2 ⟨Finset.mem_univ _, by
                convert hc using 1; ext x; induction x using Fin.lastCases <;> simp [π]⟩⟩
            let a₀ := F.min' hFne
            have ha₀ : a₀ ∈ F := F.min'_mem hFne
            have hle : (F.erase a₀).card ≤ (P.filter fun p ↦ u ∈ B p.1 p.2).card := by
              refine Finset.card_le_card_of_injOn (fun a ↦ (a₀, a)) (fun a ha ↦ ?_)
                (fun _ _ _ _ heq ↦ (Prod.mk.inj heq).2)
              obtain ⟨hne, haF⟩ := Finset.mem_erase.1 ha
              have hlt : a₀ < a := lt_of_le_of_ne (F.min'_le a haF) hne.symm
              simp only [Finset.mem_coe, Finset.mem_filter, P, Finset.mem_univ, true_and, B]
              exact ⟨hlt, hu, (Finset.mem_filter.1 ha₀).2, (Finset.mem_filter.1 haF).2⟩
            have hFpos : 1 ≤ F.card := Finset.card_pos.2 hFne
            rw [Finset.card_erase_of_mem ha₀] at hle; omega
          calc
            S.card = ∑ u ∈ T, (S.filter fun c ↦ π c = u).card := hfib
            _ ≤ ∑ u ∈ T, (1 + (P.filter fun p ↦ u ∈ B p.1 p.2).card) :=
              Finset.sum_le_sum hfiber_bound
            _ = T.card + ∑ p ∈ P, (B p.1 p.2).card := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
              congr 1; simp only [Finset.card_filter]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              simp only [Finset.card_filter, B, Finset.mem_filter]
              exact Finset.sum_congr rfl fun u hu ↦ by simp [hu]
        have hP_le : P.card ≤ r ^ 2 := by
          simpa [P, sq, Fintype.card_prod] using Finset.card_filter_le
            (Finset.univ : Finset (Fin r × Fin r)) (fun p ↦ p.1 < p.2)
        have hd_eq : d = (d - 1) + 1 := (Nat.sub_add_cancel hdpos).symm
        calc
          S.card ≤ T.card + ∑ p ∈ P, (B p.1 p.2).card := hS_bound
          _ ≤ polyBound (r ^ 2) m d + ∑ _ ∈ P, polyBound (r ^ 2) m (d - 1) :=
            Nat.add_le_add hT_card (Finset.sum_le_sum hB_card)
          _ = polyBound (r ^ 2) m ((d - 1) + 1) + P.card * polyBound (r ^ 2) m (d - 1) := by
            rw [← hd_eq, Finset.sum_const, smul_eq_mul]
          _ ≤ polyBound (r ^ 2) m ((d - 1) + 1) + r ^ 2 * polyBound (r ^ 2) m (d - 1) := by gcongr
          _ = polyBound (r ^ 2) (m + 1) d := by
            conv_rhs => rw [hd_eq, polyBound_succ_succ]

/-- **Füredi–Sali dichotomy theorem**:
1. If `ℱ` contains an `(i, j)`-matrix for every distinct pair `i ≠ j` in `Fin r`, then
   `forbFamily m r ℱ` grows polynomially in `m`.
2. If there exists a distinct pair `i ≠ j` in `Fin r` with no `(i, j)`-matrix in `ℱ`, then
   `2 ^ m ≤ forbFamily m r ℱ` for every `m`. -/
theorem forbFamily_dichotomy (r : ℕ) (ℱ : MatrixFamily r) :
    ((∀ i j : Fin r, i ≠ j → ∃ F ∈ ℱ, IsTwoSymbolMatrix i j F.2) →
      ∃ k : ℕ, 0 < k ∧ ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
        (forbFamily m r ℱ : ℝ) ≤ C * (m : ℝ) ^ k) ∧
    ((∃ i j : Fin r, i ≠ j ∧ ∀ F ∈ ℱ, ¬ IsTwoSymbolMatrix i j F.2) →
      ∀ m : ℕ, 2 ^ m ≤ forbFamily m r ℱ) := by
  constructor
  · intro hℱ
    let k : Fin r × Fin r → ℕ := fun p ↦ if hp : p.1 < p.2 then
      let F := (hℱ p.1 p.2 hp.ne).choose
      F.1.1 + F.1.2 else 0
    let d := ∑ p ∈ Finset.univ.filter (fun p : Fin r × Fin r ↦ p.1 < p.2), k p
    let deg := max 1 d
    let C : ℝ := (∑ t ∈ Finset.range (d + 1), ((r ^ 2 : ℕ) : ℝ) ^ t) + 1
    have hCpos : 0 < C := by
      have h0 : 0 ≤ ∑ t ∈ Finset.range (d + 1), ((r ^ 2 : ℕ) : ℝ) ^ t :=
        Finset.sum_nonneg fun t _ ↦ pow_nonneg (Nat.cast_nonneg _) t
      dsimp only [C]; linarith
    refine ⟨deg, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 d), C, hCpos, fun m hm ↦ ?_⟩
    have hnat : forbFamily m r ℱ ≤ polyBound (r ^ 2) m d := by
      refine forbFamily_le_of_forall fun n ⟨A, hsimple, hA⟩ ↦ ?_
      let S : Finset (Fin m → Fin r) := Finset.univ.image fun j i ↦ A i j
      rw [← (Finset.card_image_of_injective _ hsimple).trans (Finset.card_fin n)]
      refine card_colSet_avoid_shattersPair_le d m r k le_rfl S fun i j hij T hT hshat ↦ ?_
      have hspec := (hℱ i j hij.ne).choose_spec
      let F := (hℱ i j hij.ne).choose
      have hk_eq : k (i, j) = F.1.1 + F.1.2 := by
        dsimp only [k]; split_ifs; rfl
      obtain ⟨T₀, hT₀T, hT₀card⟩ :=
        Finset.exists_subset_card_eq (show F.1.1 + F.1.2 ≤ T.card by omega)
      have hshat₀ : ShattersPair S i j T₀ := fun f ↦ by
        obtain ⟨c, hcS, hc⟩ := hshat fun x ↦ if h : x.1 ∈ T₀ then f ⟨x.1, h⟩ else false
        exact ⟨c, hcS, fun x ↦ by
          simpa [dite_eq_left_iff.mpr (fun h ↦ (h x.2).elim)] using hc ⟨x.1, hT₀T x.2⟩⟩
      exact hA F hspec.1 ((containsConfig_iff_colMatrix hsimple).2
        (shattersPair_of_containsConfig_twoCol hij.ne hspec.2 hT₀card hshat₀))
    have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hchoose_le : ∀ t : ℕ, m.choose t ≤ m ^ t := fun t ↦
      calc
        m.choose t ≤ t.factorial * m.choose t := Nat.le_mul_of_pos_left _ (Nat.factorial_pos t)
        _ = m.descFactorial t := (Nat.descFactorial_eq_factorial_mul_choose m t).symm
        _ ≤ m ^ t := Nat.descFactorial_le_pow m t
    have hpoly : (polyBound (r ^ 2) m d : ℝ) ≤ C * (m : ℝ) ^ deg := by
      simp only [polyBound, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
      calc
        ∑ t ∈ Finset.range (d + 1), ((m.choose t : ℕ) : ℝ) * ((r : ℝ) ^ 2) ^ t
            ≤ ∑ t ∈ Finset.range (d + 1), (m : ℝ) ^ t * ((r : ℝ) ^ 2) ^ t :=
          Finset.sum_le_sum fun t _ ↦
            mul_le_mul_of_nonneg_right (by exact_mod_cast hchoose_le t) (by positivity)
        _ ≤ ∑ t ∈ Finset.range (d + 1), (m : ℝ) ^ deg * ((r : ℝ) ^ 2) ^ t :=
          Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hm_real
            ((Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)).trans (le_max_right 1 d))) (by positivity)
        _ = (m : ℝ) ^ deg * ∑ t ∈ Finset.range (d + 1), ((r : ℝ) ^ 2) ^ t := by
          rw [← Finset.mul_sum]
        _ ≤ C * (m : ℝ) ^ deg := by
          rw [mul_comm]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          dsimp only [C]; push_cast; linarith
    exact (Nat.cast_le.2 hnat).trans hpoly
  · rintro ⟨i, j, hij, hℱ⟩ m
    let A := completeTwoColMatrix i j m
    refine le_forbFamily_of_mem (A := A) ⟨?_, fun F hF hC ↦ ?_⟩
    · intro b₁ b₂ heq
      apply isSimpleMatrix_completeMatrix m; ext a
      have ha := congrFun heq a; simp only [A, completeTwoColMatrix, Matrix.map_apply] at ha
      rcases fin2_cases (completeMatrix m a b₁) with hb1 | hb1 <;>
        rcases fin2_cases (completeMatrix m a b₂) with hb2 | hb2 <;> simp_all [hij.symm]
    · obtain ⟨ρ, κ, h⟩ := hC
      apply hℱ F hF; intro a b; rw [h a b]
      simp only [A, completeTwoColMatrix, Matrix.map_apply]; split_ifs <;> simp

private lemma avoidsConfig_targetM_iff_setFamily {m : ℕ} (S : Finset (Fin m → Fin 2)) :
    AvoidsConfig targetM (colMatrix S) ↔
      ∀ X ∈ S.image colToFinset, ∀ Y ∈ S.image colToFinset,
        ¬ (2 ≤ (X \ Y).card ∧ 1 ≤ (Y \ X).card) := by
  constructor
  · intro hA X hX Y hY ⟨hXY, hYX⟩
    obtain ⟨cX, hcX, rfl⟩ := Finset.mem_image.1 hX
    obtain ⟨cY, hcY, rfl⟩ := Finset.mem_image.1 hY
    obtain ⟨T, hTXY, hTcard⟩ := Finset.exists_subset_card_eq hXY
    obtain ⟨i₀, i₁, hi₀₁, hT⟩ := Finset.card_eq_two.1 hTcard
    have hi₀ : i₀ ∈ colToFinset cX \ colToFinset cY := hTXY (hT ▸ by simp)
    have hi₁ : i₁ ∈ colToFinset cX \ colToFinset cY := hTXY (hT ▸ by simp)
    obtain ⟨j, hj⟩ := Finset.card_pos.1 hYX
    have hj_ne₀ : j ≠ i₀ := fun h ↦ (Finset.mem_sdiff.1 hj).2 (h ▸ (Finset.mem_sdiff.1 hi₀).1)
    have hj_ne₁ : j ≠ i₁ := fun h ↦ (Finset.mem_sdiff.1 hj).2 (h ▸ (Finset.mem_sdiff.1 hi₁).1)
    have hc_ne : cY ≠ cX := fun h ↦ (Finset.mem_sdiff.1 hj).2 (h ▸ (Finset.mem_sdiff.1 hj).1)
    apply hA; rw [containsConfig_colMatrix_iff]
    let ρ : Fin 3 ↪ Fin m := ⟨![i₀, i₁, j], fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp_all [hi₀₁.symm, hj_ne₀.symm, hj_ne₁.symm]⟩
    let c : Fin 2 ↪ S := ⟨![⟨cY, hcY⟩, ⟨cX, hcX⟩], fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp_all [hc_ne.symm]⟩
    have hci₀ : cX i₀ = 1 ∧ cY i₀ = 0 := by
      have := Finset.mem_sdiff.1 hi₀; simp only [colToFinset, Finset.mem_filter, Finset.mem_univ,
        true_and] at this; rcases fin2_cases (cY i₀) with hy | hy <;> simp_all
    have hci₁ : cX i₁ = 1 ∧ cY i₁ = 0 := by
      have := Finset.mem_sdiff.1 hi₁; simp only [colToFinset, Finset.mem_filter, Finset.mem_univ,
        true_and] at this; rcases fin2_cases (cY i₁) with hy | hy <;> simp_all
    have hcj : cY j = 1 ∧ cX j = 0 := by
      have := Finset.mem_sdiff.1 hj; simp only [colToFinset, Finset.mem_filter, Finset.mem_univ,
        true_and] at this; rcases fin2_cases (cX j) with hx | hx <;> simp_all
    have hρ0 : ρ 0 = i₀ := rfl
    have hρ1 : ρ 1 = i₁ := rfl
    have hρ2 : ρ 2 = j := rfl
    have hc0 : (c 0).1 = cY := rfl
    have hc1 : (c 1).1 = cX := rfl
    refine ⟨ρ, c, fun a b ↦ ?_⟩
    fin_cases a <;> fin_cases b <;> first
      | (simp [hρ0, hc0, hci₀.2]; done)
      | (simp [hρ0, hc1, hci₀.1]; done)
      | (simp [hρ1, hc0, hci₁.2]; done)
      | (simp [hρ1, hc1, hci₁.1]; done)
      | (simp [hρ2, hc0, hcj.1]; done)
      | simp [hρ2, hc1, hcj.2]
  · intro h𝒜 hc
    obtain ⟨ρ, c, h⟩ := containsConfig_colMatrix_iff.1 hc
    have h00 : (c 0).1 (ρ 0) = 0 := (h 0 0).symm; have h10 : (c 0).1 (ρ 1) = 0 := (h 1 0).symm
    have h20 : (c 0).1 (ρ 2) = 1 := (h 2 0).symm; have h01 : (c 1).1 (ρ 0) = 1 := (h 0 1).symm
    have h11 : (c 1).1 (ρ 1) = 1 := (h 1 1).symm; have h21 : (c 1).1 (ρ 2) = 0 := (h 2 1).symm
    apply h𝒜 (colToFinset (c 1).1) (Finset.mem_image_of_mem _ (c 1).2)
      (colToFinset (c 0).1) (Finset.mem_image_of_mem _ (c 0).2)
    refine ⟨?_, Finset.card_pos.2 ⟨ρ 2, by simp [colToFinset, h20, h21]⟩⟩
    have hsub : ({ρ 0, ρ 1} : Finset (Fin m)) ⊆ colToFinset (c 1).1 \ colToFinset (c 0).1 :=
      fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [colToFinset, h01, h00, h11, h10]
    calc
      2 = ({ρ 0, ρ 1} : Finset (Fin m)).card :=
        (Finset.card_pair (ρ.injective.ne (by decide))).symm
      _ ≤ (colToFinset (c 1).1 \ colToFinset (c 0).1).card := Finset.card_le_card hsub

private lemma card_union_ge_of_eq_card_inter {α : Type*} [DecidableEq α]
    {w : ℕ} (𝒲 : Finset (Finset α)) (h𝒲 : 2 ≤ 𝒲.card) (hw : ∀ X ∈ 𝒲, X.card = w)
    (hint : ∀ X ∈ 𝒲, ∀ Y ∈ 𝒲, X ≠ Y → (X ∩ Y).card = w - 1) :
    𝒲.card ≤ (𝒲.biUnion id).card ∧ 2 ≤ (𝒲.biUnion id).card := by
  let U := 𝒲.biUnion id
  obtain ⟨X₁, hX₁, Y₀, hY₀, hne10⟩ := Finset.one_lt_card.1 h𝒲
  have hwpos : 0 < w := by
    by_contra hw0; have hw0' : w = 0 := by omega
    exact hne10 ((Finset.card_eq_zero.1 ((hw X₁ hX₁).trans hw0')).trans
      (Finset.card_eq_zero.1 ((hw Y₀ hY₀).trans hw0')).symm)
  have hU_ge2 : 2 ≤ U.card := by
    have h12 : (X₁ ∪ Y₀).card = w + 1 := by
      have := Finset.card_union_add_card_inter X₁ Y₀
      rw [hw X₁ hX₁, hw Y₀ hY₀, hint X₁ hX₁ Y₀ hY₀ hne10] at this; omega
    exact (by omega : 2 ≤ w + 1).trans (h12 ▸ Finset.card_le_card (Finset.union_subset
      (fun z hz ↦ Finset.mem_biUnion.2 ⟨X₁, hX₁, hz⟩)
      (fun z hz ↦ Finset.mem_biUnion.2 ⟨Y₀, hY₀, hz⟩)))
  have huniq : ∀ Y ∈ 𝒲.erase X₁,
      ∃ (f g : α), f ∈ Y \ X₁ ∧ g ∈ X₁ \ Y ∧ Y = insert f (X₁.erase g) := fun Y hY ↦ by
    have hYW := Finset.mem_erase.1 hY
    have hsd1 : (Y \ X₁).card = 1 := by
      have := Finset.card_sdiff_add_card_inter Y X₁
      rw [Finset.inter_comm Y X₁, hw Y hYW.2, hint X₁ hX₁ Y hYW.2 hYW.1.symm] at this; omega
    have hsd2 : (X₁ \ Y).card = 1 := by
      have := Finset.card_sdiff_add_card_inter X₁ Y
      rw [hw X₁ hX₁, hint X₁ hX₁ Y hYW.2 hYW.1.symm] at this; omega
    obtain ⟨f, hf⟩ := Finset.card_eq_one.1 hsd1
    obtain ⟨g, hg⟩ := Finset.card_eq_one.1 hsd2
    have hfm : f ∈ Y \ X₁ := hf ▸ Finset.mem_singleton_self f
    have hgm : g ∈ X₁ \ Y := hg ▸ Finset.mem_singleton_self g
    refine ⟨f, g, hfm, hgm, Finset.ext fun z ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_erase]
    constructor
    · intro hz
      by_cases hz1 : z ∈ X₁
      · exact Or.inr ⟨fun h ↦ (Finset.mem_sdiff.1 hgm).2 (h ▸ hz), hz1⟩
      · have hmem : z ∈ Y \ X₁ := Finset.mem_sdiff.2 ⟨hz, hz1⟩
        rw [hf, Finset.mem_singleton] at hmem; exact Or.inl hmem
    · rintro (rfl | ⟨hzne, hz1⟩)
      · exact (Finset.mem_sdiff.1 hfm).1
      · by_contra hzY; have hmem : z ∈ X₁ \ Y := Finset.mem_sdiff.2 ⟨hz1, hzY⟩
        rw [hg, Finset.mem_singleton] at hmem; exact hzne hmem
  choose f g hfg using huniq
  have hfg_pair : ∀ Y₁ h1 Y₂ h2, g Y₁ h1 = g Y₂ h2 ∨ f Y₁ h1 = f Y₂ h2 := fun Y₁ h1 Y₂ h2 ↦ by
    by_contra hnot; push Not at hnot
    have h1m := hfg Y₁ h1; have h2m := hfg Y₂ h2
    have hsub : Y₁ ∩ Y₂ ⊆ (X₁.erase (g Y₁ h1)).erase (g Y₂ h2) := fun z hz ↦ by
      have hz1 := h1m.2.2 ▸ (Finset.mem_inter.1 hz).1
      have hz2 := h2m.2.2 ▸ (Finset.mem_inter.1 hz).2
      rw [Finset.mem_insert, Finset.mem_erase] at hz1 hz2
      rcases hz1 with rfl | ⟨hzn1, hzX1⟩
      · rcases hz2 with heq | ⟨_, hzX2⟩
        · exact (hnot.2 heq).elim
        · exact ((Finset.mem_sdiff.1 h1m.1).2 hzX2).elim
      · rcases hz2 with rfl | ⟨hzn2, _⟩
        · exact ((Finset.mem_sdiff.1 h2m.1).2 hzX1).elim
        · exact Finset.mem_erase.2 ⟨hzn2, Finset.mem_erase.2 ⟨hzn1, hzX1⟩⟩
    have hw2 : 2 ≤ w := by
      rw [← hw X₁ hX₁]
      exact Finset.one_lt_card.2 ⟨g Y₁ h1, (Finset.mem_sdiff.1 h1m.2.1).1,
        g Y₂ h2, (Finset.mem_sdiff.1 h2m.2.1).1, hnot.1⟩
    have hcard_er : ((X₁.erase (g Y₁ h1)).erase (g Y₂ h2)).card = w - 2 := by
      rw [Finset.card_erase_of_mem
          (Finset.mem_erase.2 ⟨hnot.1.symm, (Finset.mem_sdiff.1 h2m.2.1).1⟩),
        Finset.card_erase_of_mem (Finset.mem_sdiff.1 h1m.2.1).1, hw X₁ hX₁]
      omega
    have hne12 : Y₁ ≠ Y₂ := fun heq ↦ hnot.1 (by subst heq; rfl)
    have := hint Y₁ (Finset.mem_erase.1 h1).2 Y₂ (Finset.mem_erase.1 h2).2 hne12
    have := Finset.card_le_card hsub; omega
  have hY₀m : Y₀ ∈ 𝒲.erase X₁ := Finset.mem_erase.2 ⟨hne10.symm, hY₀⟩
  by_cases hconst_g : ∀ Y (hY : Y ∈ 𝒲.erase X₁), g Y hY = g Y₀ hY₀m
  · have hle : (𝒲.erase X₁).card ≤ (U \ X₁).card := by
      refine Finset.card_le_card_of_injOn
        (fun Y ↦ if hY : Y ∈ 𝒲.erase X₁ then f Y hY else f Y₀ hY₀m)
        (fun Y hY ↦ ?_) (fun Y₁ h1 Y₂ h2 heq ↦ ?_)
      · rw [Finset.mem_coe] at hY; dsimp only; split_ifs
        exact Finset.mem_sdiff.2 ⟨Finset.mem_biUnion.2 ⟨Y, (Finset.mem_erase.1 hY).2,
          (Finset.mem_sdiff.1 (hfg Y hY).1).1⟩, (Finset.mem_sdiff.1 (hfg Y hY).1).2⟩
      · rw [Finset.mem_coe] at h1 h2; dsimp only at heq; split_ifs at heq
        rw [(hfg Y₁ h1).2.2, (hfg Y₂ h2).2.2, heq, hconst_g Y₁ h1, hconst_g Y₂ h2]
    rw [Finset.card_erase_of_mem hX₁,
      Finset.card_sdiff_of_subset
        (show X₁ ⊆ U from fun z hz ↦ Finset.mem_biUnion.2 ⟨X₁, hX₁, hz⟩),
      hw X₁ hX₁] at hle
    change 𝒲.card ≤ U.card ∧ 2 ≤ U.card
    have hpos : 1 ≤ 𝒲.card := by omega
    have hwU : w ≤ U.card := by
      rw [← hw X₁ hX₁]
      exact Finset.card_le_card fun z hz ↦ Finset.mem_biUnion.2 ⟨X₁, hX₁, hz⟩
    omega
  · push Not at hconst_g; obtain ⟨Y₁, hY₁m, hg1⟩ := hconst_g
    have hconst_f : ∀ Y (hY : Y ∈ 𝒲.erase X₁), f Y hY = f Y₀ hY₀m := fun Y hY ↦ by
      by_contra hfn
      rcases hfg_pair Y hY Y₀ hY₀m with hg_0 | hf_0
      · rcases hfg_pair Y hY Y₁ hY₁m with hg_1 | hf_1
        · exact hg1 (hg_1.symm.trans hg_0)
        · rcases hfg_pair Y₁ hY₁m Y₀ hY₀m with hg_10 | hf_10
          · exact hg1 hg_10
          · exact hfn (hf_1.trans hf_10)
      · exact hfn hf_0
    have hle : (𝒲.erase X₁).card ≤ X₁.card := by
      refine Finset.card_le_card_of_injOn
        (fun Y ↦ if hY : Y ∈ 𝒲.erase X₁ then g Y hY else g Y₀ hY₀m)
        (fun Y hY ↦ by
          rw [Finset.mem_coe] at hY; dsimp only; split_ifs
          exact (Finset.mem_sdiff.1 (hfg Y hY).2.1).1)
        (fun Y₁ h1 Y₂ h2 heq ↦ by
          rw [Finset.mem_coe] at h1 h2; dsimp only at heq; split_ifs at heq
          rw [(hfg Y₁ h1).2.2, (hfg Y₂ h2).2.2, heq, hconst_f Y₁ h1, hconst_f Y₂ h2])
    rw [Finset.card_erase_of_mem hX₁, hw X₁ hX₁] at hle
    have hsubX1 : insert (f Y₀ hY₀m) X₁ ⊆ U := fun z hz ↦ (Finset.mem_insert.1 hz).elim
      (fun heq ↦ heq ▸ Finset.mem_biUnion.2 ⟨Y₀, hY₀, (Finset.mem_sdiff.1 (hfg Y₀ hY₀m).1).1⟩)
      (fun hz1 ↦ Finset.mem_biUnion.2 ⟨X₁, hX₁, hz1⟩)
    have hcard_ins : (insert (f Y₀ hY₀m) X₁).card = w + 1 := by
      rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 (hfg Y₀ hY₀m).1).2, hw X₁ hX₁]
    have hleU : w + 1 ≤ U.card := hcard_ins ▸ Finset.card_le_card hsubX1
    change 𝒲.card ≤ U.card ∧ 2 ≤ U.card
    omega

private lemma two_mul_card_avoid_targetM_aux :
    ∀ (N : ℕ) {α : Type*} [DecidableEq α] [Fintype α] (𝒜 : Finset (Finset α)),
      Fintype.card α ≤ N →
      (∀ X ∈ 𝒜, ∀ Y ∈ 𝒜, ¬ (2 ≤ (X \ Y).card ∧ 1 ≤ (Y \ X).card)) →
      2 * 𝒜.card ≤ 3 * Fintype.card α + (if (∅ : Finset α) ∈ 𝒜 then 2 else 0) := by
  intro N; induction N with
  | zero =>
    intro α _ _ 𝒜 hN _
    let _ : IsEmpty α := Fintype.card_eq_zero_iff.1 (Nat.eq_zero_of_le_zero hN)
    have hsub : 𝒜 ⊆ {(∅ : Finset α)} := fun X _ ↦ by simp [Finset.eq_empty_of_isEmpty X]
    by_cases he : (∅ : Finset α) ∈ 𝒜
    · have := Finset.card_le_card hsub; simp [he] at this ⊢; omega
    · have hemp : 𝒜 = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun X hX ↦
        he (Finset.mem_singleton.1 (hsub hX) ▸ hX)
      simp [hemp]
  | succ N ih =>
    intro α _ _ 𝒜 hN h𝒜
    have hno_empty : ∀ (𝒜' : Finset (Finset α)), (∅ : Finset α) ∉ 𝒜' →
        (∀ X ∈ 𝒜', ∀ Y ∈ 𝒜', ¬ (2 ≤ (X \ Y).card ∧ 1 ≤ (Y \ X).card)) →
        2 * 𝒜'.card ≤ 3 * Fintype.card α := by
      intro 𝒜' he' h𝒜'
      by_cases hemp : 𝒜' = ∅
      · simp [hemp]
      · have hne : 𝒜'.Nonempty := Finset.nonempty_iff_ne_empty.2 hemp
        let w₀ := (𝒜'.image Finset.card).min' (Finset.Nonempty.image hne _)
        have hw₀_le : ∀ X ∈ 𝒜', w₀ ≤ X.card := fun X hX ↦
          Finset.min'_le _ _ (Finset.mem_image_of_mem _ hX)
        have hw₀_pos : 0 < w₀ := by
          obtain ⟨X, hX, hXw⟩ := Finset.mem_image.1
            (Finset.min'_mem (𝒜'.image Finset.card) (Finset.Nonempty.image hne _))
          have hXpos : 0 < X.card :=
            Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 fun h ↦ he' (h ▸ hX))
          omega
        let W₀ : Finset (Finset α) := 𝒜'.filter fun X ↦ X.card = w₀
        have hW₀_ne : W₀.Nonempty := by
          obtain ⟨X, hX, hXw⟩ := Finset.mem_image.1
            (Finset.min'_mem (𝒜'.image Finset.card) (Finset.Nonempty.image hne _))
          exact ⟨X, Finset.mem_filter.2 ⟨hX, hXw⟩⟩
        let U₀ : Finset α := W₀.biUnion id
        have hU₀_sub : ∀ Y ∈ 𝒜' \ W₀, U₀ ⊆ Y := fun Y hY x hx ↦ by
          obtain ⟨X, hXW, hxX⟩ := Finset.mem_biUnion.1 hx
          obtain ⟨hX𝒜, hXw⟩ := Finset.mem_filter.1 hXW
          obtain ⟨hY𝒜, hYnW⟩ := Finset.mem_sdiff.1 hY
          have hlt : X.card < Y.card := by
            have := hw₀_le Y hY𝒜
            have hne : Y.card ≠ w₀ := fun heq ↦ hYnW (Finset.mem_filter.2 ⟨hY𝒜, heq⟩)
            omega
          by_contra hxY
          have h1 : 1 ≤ (X \ Y).card := Finset.card_pos.2 ⟨x, Finset.mem_sdiff.2 ⟨hxX, hxY⟩⟩
          have hXeq := Finset.card_sdiff_add_card_inter X Y
          have hYeq := Finset.card_sdiff_add_card_inter Y X; rw [Finset.inter_comm Y X] at hYeq
          exact h𝒜' Y hY𝒜 X hX𝒜 ⟨by omega, h1⟩
        let β := {x : α // x ∉ U₀}
        let drop : Finset α → Finset β := fun Y ↦ Finset.univ.filter fun x : β ↦ x.1 ∈ Y
        let 𝒜'' : Finset (Finset β) := (𝒜' \ W₀).image drop
        have hdrop_inj : Set.InjOn drop ((𝒜' \ W₀ : Finset (Finset α)) : Set (Finset α)) :=
          fun Y₁ h1 Y₂ h2 heq ↦ Finset.ext fun x ↦ by
            rw [Finset.mem_coe] at h1 h2
            by_cases hxU : x ∈ U₀
            · exact ⟨fun _ ↦ hU₀_sub Y₂ h2 hxU, fun _ ↦ hU₀_sub Y₁ h1 hxU⟩
            · have hx : (⟨x, hxU⟩ : β) ∈ drop Y₁ ↔ (⟨x, hxU⟩ : β) ∈ drop Y₂ := heq ▸ Iff.rfl
              simpa [drop] using hx
        have h𝒜''_avoid : ∀ X' ∈ 𝒜'', ∀ Y' ∈ 𝒜'',
            ¬ (2 ≤ (X' \ Y').card ∧ 1 ≤ (Y' \ X').card) := by
          intro X' hX' Y' hY' ⟨hXY, hYX⟩
          obtain ⟨X, hX, rfl⟩ := Finset.mem_image.1 hX'
          obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.1 hY'
          have hsd : ∀ A B : Finset α, (drop A \ drop B).card ≤ (A \ B).card := fun A B ↦
            Finset.card_le_card_of_injOn (fun x ↦ x.1) (fun x hx ↦ by
              simp only [Finset.mem_coe, Finset.mem_sdiff, drop, Finset.mem_filter,
                Finset.mem_univ, true_and] at hx ⊢; exact hx) (fun _ _ _ _ h ↦ Subtype.ext h)
          exact h𝒜' X (Finset.mem_sdiff.1 hX).1 Y (Finset.mem_sdiff.1 hY).1
            ⟨hXY.trans (hsd X Y), hYX.trans (hsd Y X)⟩
        have hU₀_pos : 1 ≤ U₀.card := by
          obtain ⟨X, hXW⟩ := hW₀_ne
          have hXU : X ⊆ U₀ := fun z hz ↦ Finset.mem_biUnion.2 ⟨X, hXW, hz⟩
          have := (Finset.mem_filter.1 hXW).2
          exact (by omega : 1 ≤ X.card).trans (Finset.card_le_card hXU)
        have hU₀_le : U₀.card ≤ Fintype.card α := by simpa using Finset.card_le_univ U₀
        have hβ_card : Fintype.card β = Fintype.card α - U₀.card := by
          have : (Finset.univ.filter fun x : α ↦ x ∉ U₀) = U₀ᶜ := by ext x; simp
          rw [Fintype.card_subtype, this, Finset.card_compl]
        have h𝒜''_ih := ih 𝒜'' (by omega) h𝒜''_avoid
        rw [Finset.card_image_of_injOn hdrop_inj, hβ_card] at h𝒜''_ih
        have hpart : 𝒜'.card = W₀.card + (𝒜' \ W₀).card := by
          have hsub : W₀ ⊆ 𝒜' := Finset.filter_subset _ _
          have h := Finset.card_sdiff_add_card_inter 𝒜' W₀
          rw [Finset.inter_eq_right.2 hsub] at h
          exact h.symm.trans (add_comm _ _)
        by_cases hW1 : W₀.card = 1
        · obtain ⟨X₀, hX₀eq⟩ := Finset.card_eq_one.1 hW1
          have hU₀eq : U₀ = X₀ := by ext x; simp [U₀, hX₀eq]
          have hno_empty'' : (∅ : Finset β) ∉ 𝒜'' := fun hemp' ↦ by
            obtain ⟨Y, hY, hYdrop⟩ := Finset.mem_image.1 hemp'
            have hYU : Y ⊆ U₀ := fun x hxY ↦ by
              by_contra hxU
              have : (⟨x, hxU⟩ : β) ∈ drop Y := Finset.mem_filter.2 ⟨Finset.mem_univ _, hxY⟩
              rw [hYdrop] at this; exact Finset.notMem_empty _ this
            have heq : Y = X₀ := Finset.Subset.antisymm (hU₀eq ▸ hYU) (hU₀eq ▸ hU₀_sub Y hY)
            exact (Finset.mem_sdiff.1 hY).2 (heq ▸ hX₀eq ▸ Finset.mem_singleton_self X₀)
          simp only [hno_empty'', ↓reduceIte, add_zero] at h𝒜''_ih; omega
        · have hW2 : 2 ≤ W₀.card := by have := Finset.card_pos.2 hW₀_ne; omega
          have hint : ∀ X ∈ W₀, ∀ Y ∈ W₀, X ≠ Y → (X ∩ Y).card = w₀ - 1 := fun X hX Y hY hne ↦ by
            obtain ⟨x₁, hx₁X, hx₁Y⟩ := Finset.not_subset.1 fun h ↦
              hne (Finset.eq_of_subset_of_card_le h
                ((Finset.mem_filter.1 hX).2 ▸ (Finset.mem_filter.1 hY).2.le))
            have h1 : 1 ≤ (X \ Y).card := Finset.card_pos.2 ⟨x₁, Finset.mem_sdiff.2 ⟨hx₁X, hx₁Y⟩⟩
            obtain ⟨x₂, hx₂Y, hx₂X⟩ := Finset.not_subset.1 fun h ↦
              hne.symm (Finset.eq_of_subset_of_card_le h
                ((Finset.mem_filter.1 hY).2 ▸ (Finset.mem_filter.1 hX).2.le))
            have h2 : 1 ≤ (Y \ X).card := Finset.card_pos.2 ⟨x₂, Finset.mem_sdiff.2 ⟨hx₂Y, hx₂X⟩⟩
            have hn2 : ¬ 2 ≤ (X \ Y).card := fun h ↦
              h𝒜' X (Finset.mem_filter.1 hX).1 Y (Finset.mem_filter.1 hY).1 ⟨h, h2⟩
            have := Finset.card_sdiff_add_card_inter X Y; have := (Finset.mem_filter.1 hX).2; omega
          obtain ⟨hUW, hU2⟩ := card_union_ge_of_eq_card_inter W₀ hW2
            (fun X hX ↦ (Finset.mem_filter.1 hX).2) hint
          change W₀.card ≤ U₀.card at hUW
          change 2 ≤ U₀.card at hU2
          have htail : (if (∅ : Finset β) ∈ 𝒜'' then 2 else 0) ≤ 2 := by split_ifs <;> omega
          by_cases hW2eq : W₀.card = 2 <;> omega
    by_cases he : (∅ : Finset α) ∈ 𝒜
    · have hih := hno_empty (𝒜.erase ∅) (Finset.notMem_erase _ _) fun X hX Y hY ↦
        h𝒜 X (Finset.mem_of_mem_erase hX) Y (Finset.mem_of_mem_erase hY)
      rw [Finset.card_erase_of_mem he] at hih
      have hpos : 1 ≤ 𝒜.card := Finset.card_pos.2 ⟨∅, he⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ (h he).elim)]; omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ (he h).elim), add_zero]
      exact hno_empty 𝒜 he h𝒜

/-- Exact linear bound `2 * forb m 2 targetM ≤ 3 * m + 2` for `(0,1)`-matrices avoiding
`targetM`. -/
theorem forb_targetM_two_le (m : ℕ) : 2 * forb m 2 targetM ≤ 3 * m + 2 := by
  obtain ⟨A, hA⟩ := exists_matrix_avoid_eq_forb targetM (Or.inl (by decide))
  rw [mem_avoidSet] at hA
  let S : Finset (Fin m → Fin 2) := Finset.univ.image fun j i ↦ A i j
  have hScard : S.card = forb m 2 targetM :=
    (Finset.card_image_of_injective _ hA.1).trans (Finset.card_fin _)
  have hSavoid : AvoidsConfig targetM (colMatrix S) := fun hc ↦
    hA.2 ((containsConfig_iff_colMatrix hA.1).2 hc)
  let 𝒜 : Finset (Finset (Fin m)) := S.image colToFinset
  have h𝒜card : 𝒜.card = forb m 2 targetM :=
    (Finset.card_image_of_injective _ colToFinset_injective).trans hScard
  have hbound := two_mul_card_avoid_targetM_aux m 𝒜 (by simp)
    ((avoidsConfig_targetM_iff_setFamily S).1 hSavoid)
  rw [h𝒜card, Fintype.card_fin] at hbound
  have htail : (if (∅ : Finset (Fin m)) ∈ 𝒜 then 2 else 0) ≤ 2 := by split_ifs <;> omega
  omega

private def prefCol (m k : ℕ) : Fin m → Fin 2 :=
  fun i ↦ if i.1 < k then 1 else 0

private def spikeCol (m j : ℕ) : Fin m → Fin 2 :=
  fun i ↦ if i.1 < 2 * j ∨ i.1 = 2 * j + 1 then 1 else 0

private lemma zero_lt_one_of_mem_extremalCols {m : ℕ} {c : Fin m → Fin 2}
    (hc : c ∈ (Finset.range (m + 1)).image (prefCol m) ∪
      (Finset.range (m / 2)).image (spikeCol m))
    {a b : Fin m} (hab : a.1 < b.1) (ha : c a = 0) (hb : c b = 1) :
    ∃ j < m / 2, c = spikeCol m j ∧ a.1 = 2 * j ∧ b.1 = 2 * j + 1 := by
  rcases Finset.mem_union.1 hc with hp | hs
  · obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hp
    dsimp only [prefCol] at ha hb
    split_ifs at ha hb <;> simp_all; omega
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hs
    refine ⟨j, Finset.mem_range.1 hj, rfl, ?_⟩
    dsimp only [spikeCol] at ha hb
    split_ifs at ha hb <;> simp_all; omega

/-- Exact binary forbidden number `forb m 2 targetM = 3 * m / 2 + 1` (`⌊3m/2⌋ + 1`) for
`(0,1)`-matrices avoiding `targetM`. -/
theorem forb_targetM_two_eq (m : ℕ) : forb m 2 targetM = 3 * m / 2 + 1 := by
  have h_upper := forb_targetM_two_le m
  let P : Finset (Fin m → Fin 2) := (Finset.range (m + 1)).image (prefCol m)
  let Q : Finset (Fin m → Fin 2) := (Finset.range (m / 2)).image (spikeCol m)
  let S : Finset (Fin m → Fin 2) := P ∪ Q
  have hP_inj : Set.InjOn (prefCol m) (Finset.range (m + 1) : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · have hi := congrFun heq ⟨k₁, by omega⟩
      dsimp only [prefCol] at hi
      simp [hlt] at hi
    · rfl
    · have hi := congrFun heq ⟨k₂, by omega⟩
      dsimp only [prefCol] at hi
      simp [hgt] at hi
  have hQ_inj : Set.InjOn (spikeCol m) (Finset.range (m / 2) : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
    have ha : spikeCol m j₂ ⟨2 * j₁, by omega⟩ = 0 := by
      rw [← heq]; simp [spikeCol]
    have hb : spikeCol m j₂ ⟨2 * j₁ + 1, by omega⟩ = 1 := by
      rw [← heq]; simp [spikeCol]
    dsimp only [spikeCol] at ha hb
    split_ifs at ha hb <;> simp_all; omega
  have hPQ_disj : Disjoint P Q := Finset.disjoint_left.2 fun c hcP hcQ ↦ by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hcQ
    rw [Finset.mem_range] at hj
    obtain ⟨k, _, hk⟩ := Finset.mem_image.1 hcP
    have ha : prefCol m k ⟨2 * j, by omega⟩ = 0 := by rw [hk]; simp [spikeCol]
    have hb : prefCol m k ⟨2 * j + 1, by omega⟩ = 1 := by rw [hk]; simp [spikeCol]
    dsimp only [prefCol] at ha hb
    split_ifs at ha hb <;> simp_all; omega
  have hScard : S.card = 3 * m / 2 + 1 := by
    rw [Finset.card_union_of_disjoint hPQ_disj, Finset.card_image_of_injOn hP_inj,
      Finset.card_image_of_injOn hQ_inj, Finset.card_range, Finset.card_range]
    omega
  have hSavoid : AvoidsConfig targetM (colMatrix S) := by
    intro hc
    obtain ⟨ρ, κ, h⟩ := containsConfig_colMatrix_iff.1 hc
    let r₀ := ρ 0
    let r₁ := ρ 1
    let r₂ := ρ 2
    let c₁ := (κ 0).1
    let c₂ := (κ 1).1
    have hc₁S : c₁ ∈ S := (κ 0).2
    have hc₂S : c₂ ∈ S := (κ 1).2
    have hr01 : r₀.1 ≠ r₁.1 := fun heq ↦ ρ.injective.ne (by decide) (Fin.ext heq)
    have hr02 : r₀.1 ≠ r₂.1 := fun heq ↦ ρ.injective.ne (by decide) (Fin.ext heq)
    have hr12 : r₁.1 ≠ r₂.1 := fun heq ↦ ρ.injective.ne (by decide) (Fin.ext heq)
    have hc₁0 : c₁ r₀ = 0 := (h 0 0).symm
    have hc₂0 : c₂ r₀ = 1 := (h 0 1).symm
    have hc₁1 : c₁ r₁ = 0 := (h 1 0).symm
    have hc₂1 : c₂ r₁ = 1 := (h 1 1).symm
    have hc₁2 : c₁ r₂ = 1 := (h 2 0).symm
    have hc₂2 : c₂ r₂ = 0 := (h 2 1).symm
    have hswap : ∀ u v : Fin m, u.1 ≠ v.1 → c₁ v = 0 → c₂ u = 1 → c₂ v = 1 →
        r₂.1 < u.1 → False := by
      intro u v huv hc₁v hc₂u hc₂v hr₂u
      obtain ⟨j, _, hc₂_eq, hr₂j, huj⟩ :=
        zero_lt_one_of_mem_extremalCols hc₂S hr₂u hc₂2 hc₂u
      have hv_lt : v.1 < r₂.1 := by
        rw [hc₂_eq] at hc₂v
        dsimp only [spikeCol] at hc₂v
        split_ifs at hc₂v <;> simp_all; omega
      obtain ⟨j', _, _, _, hr₂j'⟩ :=
        zero_lt_one_of_mem_extremalCols hc₁S hv_lt hc₁v hc₁2
      omega
    by_cases hr₂0 : r₂.1 < r₀.1
    · exact hswap r₀ r₁ hr01 hc₁1 hc₂0 hc₂1 hr₂0
    · by_cases hr₂1 : r₂.1 < r₁.1
      · exact hswap r₁ r₀ hr01.symm hc₁0 hc₂1 hc₂0 hr₂1
      · obtain ⟨j₀, _, _, hr₀j, hr₂j₀⟩ :=
          zero_lt_one_of_mem_extremalCols hc₁S (by omega : r₀.1 < r₂.1) hc₁0 hc₁2
        obtain ⟨j₁, _, _, hr₁j, hr₂j₁⟩ :=
          zero_lt_one_of_mem_extremalCols hc₁S (by omega : r₁.1 < r₂.1) hc₁1 hc₁2
        omega
  have h_lower : 3 * m / 2 + 1 ≤ forb m 2 targetM :=
    hScard ▸ le_forb_of_mem ⟨isSimpleMatrix_colMatrix S, hSavoid⟩
  omega

end Background

end Papers.arxiv_2312_11446
