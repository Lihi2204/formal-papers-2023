module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Resch, Chen Yuan, Yihan Zhang,
   "Tight Bounds on List-Decodable and List-Recoverable Zero-Rate Codes", arXiv:2309.01800 (v1),
   https://arxiv.org/abs/2309.01800. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01800.Defs
public import Papers.arxiv_2309_01800.SimplexDefs
public import Papers.arxiv_2309_01800.ListDecRadius

/-!
# Coordinate Projections and Random-Like Tuple Abundance for List-Decoding

Coordinate-projection radius preservation and the random-like tuple abundance dichotomy for
`arXiv:2309.01800v1` (`list-dec-abundance.tex`):

## Main declarations

- `projCode`, `projCode_def`, `mem_projCode`: projection of a code `C ⊆ [q]^n` onto a coordinate
  subset `A ⊆ [n]`.
- `radCodeH_projection_subcode`: a radius upper bound on `projCode A C` yields a
  subcode `C' ⊆ C` of size at least `|C| / q` with corresponding radius bound on `[n]`.
- `exists_randomLike_or_biased_subcode`: every sufficiently large code
  either has a large subcode of radius `≤ 1 - 1 / q - δ` or contains `M^L - O(M^(L-1))`
  injective `L`-tuples whose empirical types and weighted average radii approximate those of the
  uniform distribution.

## Source correspondence

- `list-dec-abundance.tex`: `\label{lm:key}`, `\label{thm:radius}`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_2309_01800

/-! ### 1. Coordinate Projections and Radius Preservation -/

section ProjectionLemma

/-- Projection of a code `C ⊆ [q]^n` onto the coordinate subset `A ⊆ [n]`
(`list-dec-abundance.tex`). -/
noncomputable def projCode {q n : ℕ} (A : Finset (Fin n)) (C : Finset (Fin n → Fin q)) :
    Finset (Fin A.card → Fin q) := by
  classical exact C.image (fun c k ↦ c ((A.orderIsoOfFin rfl) k).1)

theorem projCode_def {q n : ℕ} (A : Finset (Fin n)) (C : Finset (Fin n → Fin q)) :
    projCode A C = C.image (fun c k ↦ c ((A.orderIsoOfFin rfl) k).1) := rfl

@[simp, grind =]
theorem mem_projCode {q n : ℕ} {A : Finset (Fin n)} {C : Finset (Fin n → Fin q)}
    {w : Fin A.card → Fin q} :
    w ∈ projCode A C ↔ ∃ c ∈ C, (fun k ↦ c ((A.orderIsoOfFin rfl) k).1) = w := by
  rw [projCode_def, Finset.mem_image]

private lemma card_filter_proj_eq {q n : ℕ} (A : Finset (Fin n)) (c : Fin n → Fin q)
    (a : Fin q) :
    (Finset.univ.filter fun k : Fin A.card ↦ c ((A.orderIsoOfFin rfl) k).1 = a).card =
      (A.filter fun j ↦ c j = a).card := by
  let e := A.orderIsoOfFin rfl
  refine Finset.card_bij (fun k _ ↦ (e k).1) (fun k hk ↦ Finset.mem_filter.mpr
    ⟨(e k).2, (Finset.mem_filter.mp hk).2⟩) (fun _ _ _ _ h ↦ e.injective (Subtype.ext h)) ?_
  intro j hj
  have hjA : j ∈ A := (Finset.mem_filter.mp hj).1
  refine ⟨e.symm ⟨j, hjA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
    congrArg Subtype.val (e.apply_symm_apply _)⟩
  rw [show (e (e.symm ⟨j, hjA⟩)).1 = j from congrArg Subtype.val (e.apply_symm_apply _)]
  exact (Finset.mem_filter.mp hj).2

private lemma hammingDist_proj_extend {q n : ℕ} (A : Finset (Fin n)) (c : Fin n → Fin q)
    (y : Fin A.card → Fin q) (a₀ : Fin q) :
    let e := A.orderIsoOfFin rfl
    let z : Fin n → Fin q := fun j ↦ if hj : j ∈ A then y (e.symm ⟨j, hj⟩) else a₀
    hammingDist c z =
      hammingDist (fun k ↦ c (e k).1) y + (Aᶜ.filter fun j ↦ c j ≠ a₀).card := by
  classical
  intro e z
  have hsplit : hammingDist c z =
      (A.filter fun j ↦ c j ≠ z j).card + (Aᶜ.filter fun j ↦ c j ≠ z j).card := by
    have hunion : Finset.univ.filter (fun j ↦ c j ≠ z j) =
        (A.filter fun j ↦ c j ≠ z j) ∪ (Aᶜ.filter fun j ↦ c j ≠ z j) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_compl]; tauto
    have hdisj : Disjoint (A.filter fun j ↦ c j ≠ z j) (Aᶜ.filter fun j ↦ c j ≠ z j) :=
      disjoint_left.mpr fun j hj₁ hj₂ ↦
        (Finset.mem_compl.mp (Finset.mem_filter.mp hj₂).1) (Finset.mem_filter.mp hj₁).1
    rw [hammingDist, hunion, Finset.card_union_of_disjoint hdisj]
  have hA : (A.filter fun j ↦ c j ≠ z j).card = hammingDist (fun k ↦ c (e k).1) y := by
    rw [hammingDist]
    refine Finset.card_bij (fun j hj ↦ e.symm ⟨j, (Finset.mem_filter.mp hj).1⟩) ?_
      (fun _ _ _ _ h ↦ congrArg Subtype.val (e.symm.injective h)) ?_
    · intro j hj
      have hjA : j ∈ A := (Finset.mem_filter.mp hj).1
      have hzj : z j = y (e.symm ⟨j, hjA⟩) := by simp [z, hjA]
      have hval : (e (e.symm ⟨j, hjA⟩)).1 = j := congrArg Subtype.val (e.apply_symm_apply _)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hval, ← hzj]; exact (Finset.mem_filter.mp hj).2
    · intro k hk
      refine ⟨(e k).1, Finset.mem_filter.mpr ⟨(e k).2, ?_⟩, ?_⟩
      · have hsymm : e.symm ⟨(e k).1, (e k).2⟩ = k := by
          have : (⟨(e k).1, (e k).2⟩ : ↥A) = e k := Subtype.ext rfl
          rw [this, e.symm_apply_apply]
        have hzk : z (e k).1 = y k := by simp [z, (e k).2, hsymm]
        rw [hzk]; exact (Finset.mem_filter.mp hk).2
      · have : (⟨(e k).1, (e k).2⟩ : ↥A) = e k := Subtype.ext rfl
        rw [this, e.symm_apply_apply]
  have hAc : (Aᶜ.filter fun j ↦ c j ≠ z j).card = (Aᶜ.filter fun j ↦ c j ≠ a₀).card := by
    congr 1; refine Finset.filter_congr fun j hj ↦ ?_
    have hjnot : j ∉ A := Finset.mem_compl.mp hj
    simp [z, hjnot]
  rw [hsplit, hA, hAc]

private lemma exists_majority_symbol_card_ne {q n : ℕ} (hq : 0 < q) (B : Finset (Fin n))
    (c : Fin n → Fin q) :
    ∃ a : Fin q, ((B.filter fun j ↦ c j ≠ a).card : ℝ) ≤ (1 - 1 / (q : ℝ)) * (B.card : ℝ) := by
  let cnt : Fin q → ℕ := fun a ↦ (B.filter fun j ↦ c j = a).card
  obtain ⟨a₀, _, ha₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin q)) cnt
    ⟨⟨0, hq⟩, Finset.mem_univ _⟩
  have hsum : B.card = ∑ a : Fin q, cnt a :=
    Finset.card_eq_sum_card_fiberwise (f := c) (s := B) (t := Finset.univ)
      fun _ _ ↦ Finset.mem_univ _
  have hle_mul : B.card ≤ q * cnt a₀ := by
    calc B.card = ∑ a : Fin q, cnt a := hsum
      _ ≤ ∑ _a : Fin q, cnt a₀ := Finset.sum_le_sum fun a _ ↦ ha₀ a (Finset.mem_univ a)
      _ = q * cnt a₀ := by simp [Finset.sum_const, smul_eq_mul]
  have hpart : cnt a₀ + (B.filter fun j ↦ c j ≠ a₀).card = B.card := by
    simpa [cnt] using B.card_filter_add_card_filter_not (fun j ↦ c j = a₀)
  have hnat : q * (B.filter fun j ↦ c j ≠ a₀).card + B.card ≤ q * B.card := by
    nlinarith [hle_mul, hpart]
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  refine ⟨a₀, ?_⟩
  have hcast : (q : ℝ) * ((B.filter fun j ↦ c j ≠ a₀).card : ℝ) + (B.card : ℝ) ≤
      (q : ℝ) * (B.card : ℝ) := by exact_mod_cast hnat
  have hdiv : ((B.filter fun j ↦ c j ≠ a₀).card : ℝ) ≤ ((q : ℝ) - 1) * (B.card : ℝ) / (q : ℝ) :=
    (le_div_iff₀ hqpos).mpr (by linarith)
  refine hdiv.trans_eq ?_; field_simp [hqpos.ne']

private lemma pigeonhole_finset_fiber {α : Type*} {q s : ℕ} (hq : 0 < q) (hs : 1 ≤ s)
    (C : Finset α) (f : α → Fin q) (hC : q * s ≤ C.card) :
    ∃ a : Fin q, s ≤ (C.filter fun c ↦ f c = a).card := by
  by_contra! hlt
  have hsum : C.card = ∑ a : Fin q, (C.filter fun c ↦ f c = a).card :=
    Finset.card_eq_sum_card_fiberwise (f := f) (s := C) (t := Finset.univ)
      fun _ _ ↦ Finset.mem_univ _
  have hle : ∑ a : Fin q, (C.filter fun c ↦ f c = a).card ≤ q * (s - 1) := by
    calc ∑ a : Fin q, (C.filter fun c ↦ f c = a).card
        ≤ ∑ _a : Fin q, (s - 1) := Finset.sum_le_sum fun a _ ↦ Nat.le_sub_one_of_lt (hlt a)
      _ = q * (s - 1) := by simp [Finset.sum_const, smul_eq_mul]
  have hq1 : q * (s - 1) < q * s := Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hs Nat.zero_lt_one) hq
  omega

private lemma target_radius_nonneg {q n : ℕ} (hq : 0 < q) (hn : 0 < n)
    (A : Finset (Fin n)) {C : Finset (Fin n → Fin q)} {ε : ℝ}
    (hrad : radCodeH (projCode A C) ≤ 1 - 1 / (q : ℝ) - ε) :
    0 ≤ 1 - 1 / (q : ℝ) - (A.card : ℝ) / (n : ℝ) * ε := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hAn : (A.card : ℝ) / (n : ℝ) ≤ 1 :=
    (div_le_one hnpos).mpr (by exact_mod_cast (by simpa using Finset.card_le_univ A : A.card ≤ n))
  by_cases hε : 0 ≤ ε
  · have hmul : (A.card : ℝ) / (n : ℝ) * ε ≤ ε := by nlinarith
    linarith [radCodeH_nonneg (projCode A C)]
  · have hmul : (A.card : ℝ) / (n : ℝ) * ε ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hε)
    have h1q : 1 / (q : ℝ) ≤ 1 := (div_le_one hqpos).mpr (by exact_mod_cast hq)
    linarith

/-- **Coordinate projection preserves radius** (`list-dec-abundance.tex`):
if a code `C ⊆ [q]^n` of size at least `q * s` projects onto `A ⊆ [n]` with Chebyshev radius at
most `1 - 1/q - ε`, then some subcode `C' ⊆ C` of size at least `s` has radius at most
`1 - 1/q - (|A| / n) * ε`. -/
theorem radCodeH_projection_subcode {q n s : ℕ} (hq : 0 < q) (hn : 0 < n)
    (A : Finset (Fin n)) {C : Finset (Fin n → Fin q)} (hC : q * s ≤ C.card) {ε : ℝ}
    (hrad : radCodeH (projCode A C) ≤ 1 - 1 / (q : ℝ) - ε) :
    ∃ C' ⊆ C, s ≤ C'.card ∧ radCodeH C' ≤ 1 - 1 / (q : ℝ) - (A.card : ℝ) / (n : ℝ) * ε := by
  classical
  have hnonneg : 0 ≤ 1 - 1 / (q : ℝ) - (A.card : ℝ) / (n : ℝ) * ε :=
    target_radius_nonneg hq hn A hrad
  by_cases hs : s = 0
  · subst hs
    exact ⟨∅, Finset.empty_subset C, le_rfl, radCodeH_le_of_center hn hnonneg
      (fun _ ↦ ⟨0, hq⟩) fun _ hc ↦ (Finset.notMem_empty _ hc).elim⟩
  · have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs
    have : NeZero q := ⟨hq.ne'⟩
    have hmaj : ∀ c : Fin n → Fin q, ∃ a : Fin q,
        ((Aᶜ.filter fun j ↦ c j ≠ a).card : ℝ) ≤ (1 - 1 / (q : ℝ)) * (Aᶜ.card : ℝ) :=
      fun c ↦ exists_majority_symbol_card_ne hq Aᶜ c
    let lam : (Fin n → Fin q) → Fin q := fun c ↦ Classical.choose (hmaj c)
    have hlam_spec : ∀ c : Fin n → Fin q,
        ((Aᶜ.filter fun j ↦ c j ≠ lam c).card : ℝ) ≤ (1 - 1 / (q : ℝ)) * (Aᶜ.card : ℝ) :=
      fun c ↦ Classical.choose_spec (hmaj c)
    obtain ⟨a₀, ha₀⟩ := pigeonhole_finset_fiber hq hs1 C lam hC
    refine ⟨C.filter fun c ↦ lam c = a₀, Finset.filter_subset _ _, ha₀, ?_⟩
    obtain ⟨y, hy⟩ := exists_radCodeH_center (projCode A C)
    let e := A.orderIsoOfFin rfl
    let z : Fin n → Fin q := fun j ↦ if hj : j ∈ A then y (e.symm ⟨j, hj⟩) else a₀
    refine radCodeH_le_of_center hn hnonneg z fun c' hc' ↦ ?_
    obtain ⟨hc'C, hlam_eq⟩ := Finset.mem_filter.mp hc'
    have hAc_bound : ((Aᶜ.filter fun j ↦ c' j ≠ a₀).card : ℝ) ≤
        (1 - 1 / (q : ℝ)) * ((n : ℝ) - (A.card : ℝ)) := by
      have hAc_card : Aᶜ.card = n - A.card := by simp [Finset.card_compl]
      have hAn : A.card ≤ n := by simpa using Finset.card_le_univ A
      have hbound := hlam_spec c'
      rwa [hlam_eq, hAc_card, Nat.cast_sub hAn] at hbound
    have hA_bound : ((hammingDist (fun k ↦ c' (e k).1) y : ℕ) : ℝ) ≤
        (A.card : ℝ) * (1 - 1 / (q : ℝ) - ε) := by
      by_cases hA0 : A.card = 0
      · have : IsEmpty (Fin A.card) := by rw [hA0]; infer_instance
        simp [hA0, hammingDist]
      · have hApos : (0 : ℝ) < A.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hA0)
        have hdiv : (hammingDist (fun k ↦ c' (e k).1) y : ℝ) / (A.card : ℝ) ≤
            1 - 1 / (q : ℝ) - ε :=
          (hy _ (mem_projCode.mpr ⟨c', hc'C, rfl⟩)).trans hrad
        exact ((div_le_iff₀ hApos).mp hdiv).trans_eq (mul_comm _ _)
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hcast : (hammingDist c' z : ℝ) = (hammingDist (fun k ↦ c' (e k).1) y : ℝ) +
        ((Aᶜ.filter fun j ↦ c' j ≠ a₀).card : ℝ) := by
      exact_mod_cast hammingDist_proj_extend A c' y a₀
    rw [div_le_iff₀ hnpos, hcast]
    calc (hammingDist (fun k ↦ c' (e k).1) y : ℝ) + ((Aᶜ.filter fun j ↦ c' j ≠ a₀).card : ℝ)
        ≤ (A.card : ℝ) * (1 - 1 / (q : ℝ) - ε) +
            (1 - 1 / (q : ℝ)) * ((n : ℝ) - (A.card : ℝ)) := add_le_add hA_bound hAc_bound
      _ = (1 - 1 / (q : ℝ) - (A.card : ℝ) / (n : ℝ) * ε) * (n : ℝ) := by
            field_simp [hnpos.ne']; ring

end ProjectionLemma

/-! ### 2. Analytic, Binomial, and Single-Block Counting Helpers -/

section AbundanceHelpers

private lemma exists_delta0_bounds (q L : ℕ) (hq : 2 ≤ q) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ((q : ℝ) - 1) * δ₀ ≤ 1 / (2 * (q : ℝ)) ∧
      ((q : ℝ)⁻¹ + δ₀) ^ L - (q : ℝ)⁻¹ ^ L ≤ ε ∧
      (q : ℝ)⁻¹ ^ L - ((q : ℝ)⁻¹ - ((q : ℝ) - 1) * δ₀) ^ L ≤ ε := by
  have hqr : (2 : ℝ) ≤ q := Nat.cast_le.mpr hq
  have hqpos : (0 : ℝ) < q := by linarith
  have hq1pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  let g₁ : ℝ → ℝ := fun x ↦ ((q : ℝ)⁻¹ + x) ^ L - (q : ℝ)⁻¹ ^ L
  let g₂ : ℝ → ℝ := fun x ↦ (q : ℝ)⁻¹ ^ L - ((q : ℝ)⁻¹ - ((q : ℝ) - 1) * x) ^ L
  have ht1 : Filter.Tendsto g₁ (nhds 0) (nhds 0) := by
    simpa [g₁] using (by dsimp [g₁]; fun_prop : ContinuousAt g₁ 0).tendsto
  have ht2 : Filter.Tendsto g₂ (nhds 0) (nhds 0) := by
    simpa [g₂] using (by dsimp [g₂]; fun_prop : ContinuousAt g₂ 0).tendsto
  obtain ⟨r₁, hr₁, hball1⟩ := Metric.tendsto_nhds_nhds.mp ht1 ε hε
  obtain ⟨r₂, hr₂, hball2⟩ := Metric.tendsto_nhds_nhds.mp ht2 ε hε
  let r₀ : ℝ := 1 / (2 * (q : ℝ) * ((q : ℝ) - 1))
  let δ₀ : ℝ := min r₀ (min (r₁ / 2) (r₂ / 2))
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (lt_min (half_pos hr₁) (half_pos hr₂))
  refine ⟨δ₀, hδ₀_pos, ?_, ?_, ?_⟩
  · refine (mul_le_mul_of_nonneg_left (min_le_left _ _) hq1pos.le).trans_eq ?_
    dsimp [r₀]; field_simp [hqpos.ne', hq1pos.ne']
  · have hlt : dist δ₀ 0 < r₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ₀_pos]
      exact (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr₁))
    have habs := hball1 hlt; rw [Real.dist_eq, sub_zero] at habs
    exact (le_abs_self _).trans habs.le
  · have hlt : dist δ₀ 0 < r₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ₀_pos]
      exact (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr₂))
    have habs := hball2 hlt; rw [Real.dist_eq, sub_zero] at habs
    exact (le_abs_self _).trans habs.le

private lemma pow_sub_le_mul_pow (M K : ℝ) (hK : 0 ≤ K) (hKM : K ≤ M) :
    ∀ {L : ℕ}, 1 ≤ L → M ^ L - (L : ℝ) * K * M ^ (L - 1) ≤ (M - K) ^ L := by
  intro L hL
  have hM : 0 ≤ M := hK.trans hKM
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      have hmul : (M ^ k - (k : ℝ) * K * M ^ (k - 1)) * (M - K) ≤ (M - K) ^ (k + 1) :=
        pow_succ (M - K) k ▸ mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hKM)
      have hpow : M ^ (k - 1) * M = M ^ k := by rw [← pow_succ, Nat.sub_add_cancel hk]
      have hextra : 0 ≤ (k : ℝ) * K ^ 2 * M ^ (k - 1) := by positivity
      have hid : (M ^ k - (k : ℝ) * K * M ^ (k - 1)) * (M - K) =
          M ^ (k + 1) - ((k + 1 : ℕ) : ℝ) * K * M ^ ((k + 1) - 1) +
            (k : ℝ) * K ^ 2 * M ^ (k - 1) := by
        rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
        calc (M ^ k - (k : ℝ) * K * M ^ (k - 1)) * (M - K)
            = M ^ k * M - K * M ^ k - (k : ℝ) * K * (M ^ (k - 1) * M) +
                (k : ℝ) * K ^ 2 * M ^ (k - 1) := by ring
          _ = M ^ k * M - ((k : ℝ) + 1) * K * M ^ k + (k : ℝ) * K ^ 2 * M ^ (k - 1) := by
                rw [hpow]; ring
      linarith

private lemma abs_avgRad_sub_fLD_le {q n L : ℕ} (hq : 0 < q) (hn : 0 < n)
    (t : Fin L → Fin n → Fin q) {ε : ℝ} (hε : 0 ≤ ε)
    (ht : ∀ u : Fin L → Fin q, |tupleType t u - (q : ℝ)⁻¹ ^ L| ≤ ε)
    {ω : Fin L → ℝ} (hω : ω ∈ Optimization.piStdSimplex (Fin L)) :
    |avgRad ω (phiVec ∘ t) - fLD (uniformDist q) ω| ≤ (q : ℝ) ^ L * ε := by
  have hω_prob := Optimization.mem_piStdSimplex_iff.mp hω
  have hprod : ∀ u : Fin L → Fin q, (∏ i : Fin L, uniformDist q (u i)) = (q : ℝ)⁻¹ ^ L := by
    intro u; simp only [uniformDist_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hdiff : avgRad ω (phiVec ∘ t) - fLD (uniformDist q) ω =
      ∑ u : Fin L → Fin q, ((q : ℝ)⁻¹ ^ L - tupleType t u) * maxOmega ω u := by
    rw [avgRad_eq_one_sub_sum_tupleType hq hn hω t, fLD_def]
    simp_rw [hprod]
    have hsplit : (1 - ∑ u : Fin L → Fin q, tupleType t u * maxOmega ω u) -
        (1 - ∑ u : Fin L → Fin q, (q : ℝ)⁻¹ ^ L * maxOmega ω u) =
        ∑ u : Fin L → Fin q, ((q : ℝ)⁻¹ ^ L * maxOmega ω u - tupleType t u * maxOmega ω u) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [hsplit]
    exact Finset.sum_congr rfl fun u _ ↦ by ring
  have hmax_bounds : ∀ u : Fin L → Fin q, 0 ≤ maxOmega ω u ∧ maxOmega ω u ≤ 1 := by
    intro u; rw [maxOmega_def]; simp only [hq, dite_true]
    refine ⟨le_trans (Finset.sum_nonneg fun i _ ↦ by
        split_ifs <;> [exact hω_prob.nonneg i; exact le_rfl])
      (Finset.le_sup' (fun a : Fin q ↦ ∑ i : Fin L, if u i = a then ω i else 0)
        (Finset.mem_univ ⟨0, hq⟩)), Finset.sup'_le _ _ fun a _ ↦ ?_⟩
    calc ∑ i : Fin L, (if u i = a then ω i else 0) ≤ ∑ i : Fin L, ω i :=
          Finset.sum_le_sum fun i _ ↦ by split_ifs <;> [exact le_rfl; exact hω_prob.nonneg i]
      _ = 1 := hω_prob.sum_eq_one
  rw [hdiff]
  calc |∑ u : Fin L → Fin q, ((q : ℝ)⁻¹ ^ L - tupleType t u) * maxOmega ω u|
      ≤ ∑ u : Fin L → Fin q, |((q : ℝ)⁻¹ ^ L - tupleType t u) * maxOmega ω u| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ u : Fin L → Fin q, |tupleType t u - (q : ℝ)⁻¹ ^ L| * maxOmega ω u :=
        Finset.sum_congr rfl fun u _ ↦ by
          rw [abs_mul, abs_sub_comm, abs_of_nonneg (hmax_bounds u).1]
    _ ≤ ∑ _u : Fin L → Fin q, ε * 1 := Finset.sum_le_sum fun u _ ↦
        mul_le_mul (ht u) (hmax_bounds u).2 (hmax_bounds u).1 hε
    _ = (q : ℝ) ^ L * ε := by simp [Finset.sum_const, nsmul_eq_mul]

private def blockSet {q n k : ℕ} (v : Fin k → Fin q) (t : Fin k → Fin n → Fin q) :
    Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ (fun i : Fin k ↦ t i j) = v

private lemma blockSet_snoc {q n k : ℕ} (v' : Fin (k + 1) → Fin q)
    (t : Fin k → Fin n → Fin q) (c : Fin n → Fin q) :
    blockSet v' (Fin.snoc t c) =
      (blockSet (v' ∘ Fin.castSucc) t).filter fun j ↦ c j = v' (Fin.last k) := by
  ext j
  simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and, funext_iff,
    Fin.forall_fin_succ']
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ by simpa [Fin.snoc_castSucc] using h1 i,
      by simpa [Fin.snoc_last] using h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ by simpa [Fin.snoc_castSucc] using h1 i,
      by simpa [Fin.snoc_last] using h2⟩⟩

private lemma card_bad_block_lt {q n s : ℕ} (hn : 0 < n)
    {C : Finset (Fin n → Fin q)} {δ₀ μ δ : ℝ} (hδ₀ : 0 < δ₀)
    (hδ₀_le : δ₀ ≤ 1 - 1 / (q : ℝ)) (hμ : 0 < μ) (hδ : δ = μ * δ₀)
    (hno : ¬ ∃ C' ⊆ C, s ≤ C'.card ∧ radCodeH C' ≤ 1 - 1 / (q : ℝ) - δ)
    {A : Finset (Fin n)} (hA : μ * (n : ℝ) ≤ (A.card : ℝ)) (a : Fin q) :
    (C.filter fun c ↦
      (1 / (q : ℝ) + δ₀) * (A.card : ℝ) < ((A.filter fun j ↦ c j = a).card : ℝ)).card < q * s := by
  classical
  let Bad := C.filter fun c ↦
    (1 / (q : ℝ) + δ₀) * (A.card : ℝ) < ((A.filter fun j ↦ c j = a).card : ℝ)
  change Bad.card < q * s
  by_contra! hge
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hApos : (0 : ℝ) < A.card := lt_of_lt_of_le (mul_pos hμ hnpos) hA
  have hAcard_pos : 0 < A.card := Nat.cast_pos.mp hApos
  have hqpos : 0 < q := Fin.pos a
  have hproj_rad : radCodeH (projCode A Bad) ≤ 1 - 1 / (q : ℝ) - δ₀ := by
    refine radCodeH_le_of_center hAcard_pos (sub_nonneg.mpr hδ₀_le) (fun _ ↦ a) fun w hw ↦ ?_
    obtain ⟨c, hcBad, hcw⟩ := mem_projCode.mp hw
    have hc_lt := (Finset.mem_filter.mp hcBad).2
    have hmatch : (Finset.univ.filter fun k : Fin A.card ↦ w k = a).card =
        (A.filter fun j ↦ c j = a).card := hcw ▸ card_filter_proj_eq A c a
    have hpart : hammingDist w (fun _ ↦ a) +
        (Finset.univ.filter fun k : Fin A.card ↦ w k = a).card = A.card := by
      rw [hammingDist, add_comm]
      simpa using (Finset.univ : Finset (Fin A.card)).card_filter_add_card_filter_not
        (fun k ↦ w k = a)
    have hcast : (hammingDist w (fun _ ↦ a) : ℝ) +
        ((A.filter fun j ↦ c j = a).card : ℝ) = (A.card : ℝ) := by
      exact_mod_cast (hmatch ▸ hpart)
    rw [div_le_iff₀ hApos]; linarith
  obtain ⟨C', hC'Bad, hC's, hC'rad⟩ := radCodeH_projection_subcode hqpos hn A hge hproj_rad
  have hδ_le : δ ≤ (A.card : ℝ) / (n : ℝ) * δ₀ :=
    hδ ▸ mul_le_mul_of_nonneg_right ((le_div_iff₀ hnpos).mpr hA) hδ₀.le
  exact hno ⟨C', hC'Bad.trans (Finset.filter_subset _ _), hC's, hC'rad.trans (by linarith)⟩

private lemma card_bad_all_le {q n s : ℕ} (hn : 0 < n)
    {C : Finset (Fin n → Fin q)} {δ₀ μ δ : ℝ} (hδ₀ : 0 < δ₀)
    (hδ₀_le : δ₀ ≤ 1 - 1 / (q : ℝ)) (hμ : 0 < μ) (hδ : δ = μ * δ₀)
    (hno : ¬ ∃ C' ⊆ C, s ≤ C'.card ∧ radCodeH C' ≤ 1 - 1 / (q : ℝ) - δ)
    {A : Finset (Fin n)} (hA : μ * (n : ℝ) ≤ (A.card : ℝ)) :
    (C.filter fun c ↦ ¬ ∀ a : Fin q, ((A.filter fun j ↦ c j = a).card : ℝ) ≤
        (1 / (q : ℝ) + δ₀) * (A.card : ℝ)).card ≤ q ^ 2 * s := by
  classical
  let BadA : Fin q → Finset (Fin n → Fin q) := fun a ↦
    C.filter fun c ↦ (1 / (q : ℝ) + δ₀) * (A.card : ℝ) < ((A.filter fun j ↦ c j = a).card : ℝ)
  have hsub : C.filter (fun c ↦ ¬ ∀ a : Fin q, ((A.filter fun j ↦ c j = a).card : ℝ) ≤
      (1 / (q : ℝ) + δ₀) * (A.card : ℝ)) ⊆ Finset.univ.biUnion BadA := by
    intro c hc
    obtain ⟨hcC, hcnot⟩ := Finset.mem_filter.mp hc
    push Not at hcnot
    obtain ⟨a, ha⟩ := hcnot
    exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, Finset.mem_filter.mpr ⟨hcC, ha⟩⟩
  calc (C.filter _).card ≤ (Finset.univ.biUnion BadA).card := Finset.card_le_card hsub
    _ ≤ ∑ a : Fin q, (BadA a).card := Finset.card_biUnion_le
    _ ≤ ∑ _a : Fin q, q * s :=
        Finset.sum_le_sum fun a _ ↦ (card_bad_block_lt hn hδ₀ hδ₀_le hμ hδ hno hA a).le
    _ = q ^ 2 * s := by simp [Finset.sum_const, smul_eq_mul, sq, mul_assoc]

private lemma lower_bound_of_all_upper_bound {q n : ℕ} (hq : 2 ≤ q) (A : Finset (Fin n))
    (c : Fin n → Fin q) {δ₀ : ℝ}
    (hupper : ∀ a : Fin q, ((A.filter fun j ↦ c j = a).card : ℝ) ≤
      (1 / (q : ℝ) + δ₀) * (A.card : ℝ)) (x : Fin q) :
    ((q : ℝ)⁻¹ - ((q : ℝ) - 1) * δ₀) * (A.card : ℝ) ≤
      ((A.filter fun j ↦ c j = x).card : ℝ) := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hsum_nat : A.card = ∑ a : Fin q, (A.filter fun j ↦ c j = a).card :=
    Finset.card_eq_sum_card_fiberwise (f := c) (s := A) (t := Finset.univ)
      fun _ _ ↦ Finset.mem_univ _
  have hsplit : ((A.filter fun j ↦ c j = x).card : ℝ) +
      ∑ a ∈ Finset.univ.erase x, ((A.filter fun j ↦ c j = a).card : ℝ) = (A.card : ℝ) := by
    exact_mod_cast (Finset.add_sum_erase Finset.univ
      (fun a ↦ (A.filter fun j ↦ c j = a).card) (Finset.mem_univ x)).trans hsum_nat.symm
  have hrest_le : ∑ a ∈ Finset.univ.erase x, ((A.filter fun j ↦ c j = a).card : ℝ) ≤
      ((q : ℝ) - 1) * (1 / (q : ℝ) + δ₀) * (A.card : ℝ) := by
    calc ∑ a ∈ Finset.univ.erase x, ((A.filter fun j ↦ c j = a).card : ℝ)
        ≤ ∑ _a ∈ Finset.univ.erase x, (1 / (q : ℝ) + δ₀) * (A.card : ℝ) :=
          Finset.sum_le_sum fun a _ ↦ hupper a
      _ = ((q : ℝ) - 1) * (1 / (q : ℝ) + δ₀) * (A.card : ℝ) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one,
            mul_assoc]
  have hcalc : (A.card : ℝ) - ((q : ℝ) - 1) * (1 / (q : ℝ) + δ₀) * (A.card : ℝ) =
      ((q : ℝ)⁻¹ - ((q : ℝ) - 1) * δ₀) * (A.card : ℝ) := by
    field_simp [hqpos.ne']; ring
  linarith

end AbundanceHelpers

/-! ### 3. Random-Like Tuple Abundance Dichotomy -/

section AbundanceTheorem

private noncomputable def goodPrefixes {q n : ℕ} (δ₀ : ℝ) (C : Finset (Fin n → Fin q)) (k : ℕ) :
    Finset (Fin k → Fin n → Fin q) := by
  classical
  exact Finset.univ.filter fun t : Fin k → Fin n → Fin q ↦
    Function.Injective t ∧ (∀ i : Fin k, t i ∈ C) ∧
      ∀ v : Fin k → Fin q,
        ((q : ℝ)⁻¹ - ((q : ℝ) - 1) * δ₀) ^ k * (n : ℝ) ≤ ((blockSet v t).card : ℝ) ∧
          ((blockSet v t).card : ℝ) ≤ ((q : ℝ)⁻¹ + δ₀) ^ k * (n : ℝ)

private lemma mem_goodPrefixes {q n k : ℕ} {δ₀ : ℝ} {C : Finset (Fin n → Fin q)}
    {t : Fin k → Fin n → Fin q} :
    t ∈ goodPrefixes δ₀ C k ↔
      Function.Injective t ∧ (∀ i : Fin k, t i ∈ C) ∧
        ∀ v : Fin k → Fin q,
          ((q : ℝ)⁻¹ - ((q : ℝ) - 1) * δ₀) ^ k * (n : ℝ) ≤ ((blockSet v t).card : ℝ) ∧
            ((blockSet v t).card : ℝ) ≤ ((q : ℝ)⁻¹ + δ₀) ^ k * (n : ℝ) := by
  classical simp [goodPrefixes]

private lemma card_goodPrefixes_ge {q n L s : ℕ} (hq : 2 ≤ q) (hn : 0 < n)
    {C : Finset (Fin n → Fin q)} {δ₀ μ δ : ℝ} (hδ₀ : 0 < δ₀)
    (hlow_pos : 0 < (q : ℝ)⁻¹ - ((q : ℝ) - 1) * δ₀)
    (hlow_le1 : (q : ℝ)⁻¹ - ((q : ℝ) - 1) * δ₀ ≤ 1)
    (hδ₀_le : δ₀ ≤ 1 - 1 / (q : ℝ)) (hμ_def : μ = ((q : ℝ)⁻¹ - ((q : ℝ) - 1) * δ₀) ^ L)
    (hδ : δ = μ * δ₀)
    (hno : ¬ ∃ C' ⊆ C, s ≤ C'.card ∧ radCodeH C' ≤ 1 - 1 / (q : ℝ) - δ) :
    ∀ {k : ℕ}, k ≤ L →
      (C.card - (L + q ^ (L + 2) * s)) ^ k ≤ (goodPrefixes δ₀ C k).card := by
  classical
  have hμ : 0 < μ := hμ_def ▸ pow_pos hlow_pos L
  intro k hkL
  induction k with
  | zero =>
      rw [pow_zero]
      refine Finset.card_pos.mpr ⟨Fin.elim0, mem_goodPrefixes.mpr
        ⟨fun a _ _ ↦ Fin.elim0 a, fun i ↦ Fin.elim0 i, fun v ↦ ?_⟩⟩
      have hblk : blockSet v (Fin.elim0 : Fin 0 → Fin n → Fin q) = Finset.univ := by
        ext j; simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact funext fun i ↦ Fin.elim0 i
      rw [hblk, Finset.card_univ, Fintype.card_fin, pow_zero, pow_zero, one_mul]
      exact ⟨le_rfl, le_rfl⟩
  | succ k ih =>
      have hk : k ≤ L := Nat.le_of_succ_le hkL
      let K : ℕ := L + q ^ (L + 2) * s
      let badImg : (Fin k → Fin n → Fin q) → Finset (Fin n → Fin q) :=
        fun t ↦ Finset.univ.image t
      let badBlk : (Fin k → Fin n → Fin q) → Finset (Fin n → Fin q) :=
        fun t ↦ Finset.univ.biUnion fun v : Fin k → Fin q ↦ C.filter fun c ↦
          ¬ ∀ a : Fin q, (((blockSet v t).filter fun j ↦ c j = a).card : ℝ) ≤
            (1 / (q : ℝ) + δ₀) * ((blockSet v t).card : ℝ)
      let goodExt : (Fin k → Fin n → Fin q) → Finset (Fin n → Fin q) :=
        fun t ↦ C \ (badImg t ∪ badBlk t)
      have hgoodExt_card : ∀ t ∈ goodPrefixes δ₀ C k, C.card - K ≤ (goodExt t).card := by
        intro t ht
        have ht_blk := (mem_goodPrefixes.mp ht).2.2
        have hbadImg_le : (badImg t).card ≤ L :=
          Finset.card_image_le.trans (by simp [hk])
        have hbadBlk_le : (badBlk t).card ≤ q ^ (L + 2) * s := by
          have hblk_each : ∀ v : Fin k → Fin q,
              (C.filter fun c ↦ ¬ ∀ a : Fin q,
                (((blockSet v t).filter fun j ↦ c j = a).card : ℝ) ≤
                  (1 / (q : ℝ) + δ₀) * ((blockSet v t).card : ℝ)).card ≤ q ^ 2 * s := fun v ↦ by
            have hpow_le : μ ≤ ((q : ℝ)⁻¹ - ((q : ℝ) - 1) * δ₀) ^ k :=
              hμ_def ▸ pow_le_pow_of_le_one hlow_pos.le hlow_le1 hk
            have hA_low : μ * (n : ℝ) ≤ ((blockSet v t).card : ℝ) :=
              (mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg n)).trans (ht_blk v).1
            exact card_bad_all_le hn hδ₀ hδ₀_le hμ hδ hno hA_low
          calc (badBlk t).card ≤ ∑ v : Fin k → Fin q, _ := Finset.card_biUnion_le
            _ ≤ ∑ _v : Fin k → Fin q, q ^ 2 * s := Finset.sum_le_sum fun v _ ↦ hblk_each v
            _ = q ^ (k + 2) * s := by
                simp [Finset.sum_const, smul_eq_mul, ← mul_assoc, ← pow_add]
            _ ≤ q ^ (L + 2) * s := Nat.mul_le_mul_right s
                (Nat.pow_le_pow_right (by omega : 1 ≤ q) (Nat.add_le_add_right hk 2))
        have hbad_le : (badImg t ∪ badBlk t).card ≤ K :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add hbadImg_le hbadBlk_le)
        have hsub : C ⊆ goodExt t ∪ (badImg t ∪ badBlk t) := fun x hx ↦ by
          by_cases hxB : x ∈ badImg t ∪ badBlk t <;> simp [goodExt, hx, hxB]
        have hsdiff := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        omega
      let S := (goodPrefixes δ₀ C k).sigma goodExt
      have hmap : ∀ p ∈ S, Fin.snoc p.1 p.2 ∈ goodPrefixes δ₀ C (k + 1) := by
        intro p hp
        obtain ⟨ht, hc⟩ := Finset.mem_sigma.mp hp
        obtain ⟨ht_inj, ht_mem, ht_blk⟩ := mem_goodPrefixes.mp ht
        have hcC : p.2 ∈ C := (Finset.mem_sdiff.mp hc).1
        have hc_not := (Finset.mem_sdiff.mp hc).2
        refine mem_goodPrefixes.mpr ⟨?_, ?_, ?_⟩
        · intro i₁ i₂ h12
          induction i₁ using Fin.lastCases with
          | last =>
              induction i₂ using Fin.lastCases with
              | last => rfl
              | cast j₂ =>
                  rw [Fin.snoc_last, Fin.snoc_castSucc] at h12
                  exact absurd (Finset.mem_union_left _
                    (Finset.mem_image.mpr ⟨j₂, Finset.mem_univ _, h12.symm⟩)) hc_not
          | cast j₁ =>
              induction i₂ using Fin.lastCases with
              | last =>
                  rw [Fin.snoc_castSucc, Fin.snoc_last] at h12
                  exact absurd (Finset.mem_union_left _
                    (Finset.mem_image.mpr ⟨j₁, Finset.mem_univ _, h12⟩)) hc_not
              | cast j₂ =>
                  rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at h12
                  exact congrArg Fin.castSucc (ht_inj h12)
        · intro i
          induction i using Fin.lastCases with
          | last => rw [Fin.snoc_last]; exact hcC
          | cast j => rw [Fin.snoc_castSucc]; exact ht_mem j
        · intro v'
          let v : Fin k → Fin q := v' ∘ Fin.castSucc
          let x : Fin q := v' (Fin.last k)
          have hupper : ∀ a : Fin q,
              (((blockSet v p.1).filter fun j ↦ p.2 j = a).card : ℝ) ≤
                (1 / (q : ℝ) + δ₀) * ((blockSet v p.1).card : ℝ) := by
            by_contra hnot
            exact hc_not (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨v, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hcC, hnot⟩⟩))
          have hlower := lower_bound_of_all_upper_bound hq (blockSet v p.1) p.2 hupper x
          have hup_x : (((blockSet v p.1).filter fun j ↦ p.2 j = x).card : ℝ) ≤
              ((q : ℝ)⁻¹ + δ₀) * ((blockSet v p.1).card : ℝ) := by simpa [one_div] using hupper x
          rw [blockSet_snoc v' p.1 p.2]
          have hprev := ht_blk v
          refine ⟨?_, ?_⟩
          · rw [pow_succ', mul_assoc]
            exact (mul_le_mul_of_nonneg_left hprev.1 hlow_pos.le).trans hlower
          · rw [pow_succ', mul_assoc]
            exact hup_x.trans (mul_le_mul_of_nonneg_left hprev.2 (by positivity))
      have hinj : Set.InjOn (fun p : Σ _ : Fin k → Fin n → Fin q, Fin n → Fin q ↦
          (Fin.snoc p.1 p.2 : Fin (k + 1) → Fin n → Fin q))
          (S : Set (Σ _ : Fin k → Fin n → Fin q, Fin n → Fin q)) := by
        intro ⟨t₁, c₁⟩ _ ⟨t₂, c₂⟩ _ h12
        have ht : t₁ = t₂ := funext fun i ↦ by
          simpa [Fin.snoc_castSucc] using congrFun h12 (Fin.castSucc i)
        have hc : c₁ = c₂ := by simpa [Fin.snoc_last] using congrFun h12 (Fin.last k)
        subst ht; subst hc; rfl
      have hS_ge : (C.card - K) ^ (k + 1) ≤ S.card := by
        calc (C.card - K) ^ (k + 1) = (C.card - K) ^ k * (C.card - K) := pow_succ _ _
          _ ≤ (goodPrefixes δ₀ C k).card * (C.card - K) := Nat.mul_le_mul_right _ (ih hk)
          _ = ∑ _t ∈ goodPrefixes δ₀ C k, (C.card - K) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ t ∈ goodPrefixes δ₀ C k, (goodExt t).card := Finset.sum_le_sum hgoodExt_card
          _ = S.card := by rw [Finset.card_sigma]
      exact hS_ge.trans (Finset.card_le_card_of_injOn _ hmap hinj)

/-- **Random-like tuple abundance dichotomy** (`list-dec-abundance.tex`):
for fixed `q ≥ 2`, `L ≥ 1`, and `ε > 0`, there exists `δ > 0` such that any sufficiently large
code `C ⊆ [q]^n` either contains a subcode `C'` of size at least `s` with Chebyshev radius at most
`1 - 1/q - δ`, or contains at least `|C|^L - cConst * |C|^(L-1)` injective `L`-tuples whose
empirical type is within `ε` of uniform and whose weighted average radius is within `q^L * ε` of
`fLD (uniformDist q) ω` for all simplex weights `ω`. -/
theorem exists_randomLike_or_biased_subcode (q L : ℕ) (hq : 2 ≤ q) (hL : 1 ≤ L)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ s : ℕ, ∃ (M₀ : ℕ) (cConst : ℝ), 0 ≤ cConst ∧
        ∀ (n : ℕ) (C : Finset (Fin n → Fin q)), M₀ ≤ C.card →
          (∃ C' ⊆ C, s ≤ C'.card ∧ radCodeH C' ≤ 1 - 1 / (q : ℝ) - δ) ∨
          (∃ T : Finset (Fin L → Fin n → Fin q),
            (∀ t ∈ T, Function.Injective t ∧ ∀ i : Fin L, t i ∈ C) ∧
            ((C.card : ℝ) ^ L - cConst * (C.card : ℝ) ^ (L - 1) ≤ (T.card : ℝ)) ∧
            ∀ t ∈ T, (∀ u : Fin L → Fin q, |tupleType t u - (q : ℝ)⁻¹ ^ L| ≤ ε) ∧
              ∀ ω ∈ Optimization.piStdSimplex (Fin L),
                |avgRad ω (phiVec ∘ t) - fLD (uniformDist q) ω| ≤ (q : ℝ) ^ L * ε) := by
  classical
  have hqpos : 0 < q := by omega
  have hqr : (2 : ℝ) ≤ q := Nat.cast_le.mpr hq
  obtain ⟨δ₀, hδ₀_pos, hδ₀_bound, hε_up, hε_low⟩ := exists_delta0_bounds q L hq hε
  let μ : ℝ := ((q : ℝ)⁻¹ - ((q : ℝ) - 1) * δ₀) ^ L
  let δ : ℝ := μ * δ₀
  have hlow_ge : 1 / (2 * (q : ℝ)) ≤ (q : ℝ)⁻¹ - ((q : ℝ) - 1) * δ₀ := by
    have h2q : 1 / (q : ℝ) - 1 / (2 * (q : ℝ)) = 1 / (2 * (q : ℝ)) := by
      have hqne : (q : ℝ) ≠ 0 := by positivity
      field_simp [hqne]; ring
    rw [← one_div]; linarith
  have hlow_pos : 0 < (q : ℝ)⁻¹ - ((q : ℝ) - 1) * δ₀ := lt_of_lt_of_le (by positivity) hlow_ge
  have hlow_le1 : (q : ℝ)⁻¹ - ((q : ℝ) - 1) * δ₀ ≤ 1 := by
    have hqinv : (q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hnn : 0 ≤ ((q : ℝ) - 1) * δ₀ := mul_nonneg (by linarith) hδ₀_pos.le
    linarith
  have hμ_pos : 0 < μ := pow_pos hlow_pos L
  have hδ₀_le_rad : δ₀ ≤ 1 - 1 / (q : ℝ) := by
    have h1 : δ₀ ≤ ((q : ℝ) - 1) * δ₀ := le_mul_of_one_le_left hδ₀_pos.le (by linarith)
    have hqinv : 1 / (q : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hqr
    have hhalf : 1 / (2 * (q : ℝ)) ≤ 1 / 4 := by
      rw [one_div_le (by positivity) (by norm_num)]; linarith
    linarith
  refine ⟨δ, mul_pos hμ_pos hδ₀_pos, fun s ↦ ?_⟩
  let K : ℕ := L + q ^ (L + 2) * s
  let M₀ : ℕ := max 2 (max s K)
  refine ⟨M₀, (L : ℝ) * (K : ℝ), by positivity, fun n C hC_card ↦ ?_⟩
  have hM2 : 2 ≤ M₀ := le_max_left _ _
  have hMK : K ≤ M₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hn : 0 < n := by
    by_contra! hn0
    have hn_eq : n = 0 := Nat.le_zero.mp hn0; subst hn_eq
    have hcard_le1 : C.card ≤ 1 := (Finset.card_le_univ C).trans (by simp)
    omega
  by_cases hcase1 : ∃ C' ⊆ C, s ≤ C'.card ∧ radCodeH C' ≤ 1 - 1 / (q : ℝ) - δ
  · exact Or.inl hcase1
  · right
    let T := goodPrefixes δ₀ C L
    refine ⟨T, fun t ht ↦ let hmem := mem_goodPrefixes.mp ht; ⟨hmem.1, hmem.2.1⟩, ?_, ?_⟩
    · have hKC : K ≤ C.card := hMK.trans hC_card
      have hcard_nat := card_goodPrefixes_ge hq hn hδ₀_pos hlow_pos hlow_le1
        hδ₀_le_rad rfl rfl hcase1 le_rfl
      have hpow := pow_sub_le_mul_pow (C.card : ℝ) (K : ℝ) (Nat.cast_nonneg K)
        (Nat.cast_le.mpr hKC) hL
      have hT_real : ((C.card - K : ℕ) : ℝ) ^ L ≤ (T.card : ℝ) := by exact_mod_cast hcard_nat
      rw [Nat.cast_sub hKC] at hT_real
      exact hpow.trans hT_real
    · intro t ht
      have htyp : ∀ u : Fin L → Fin q, |tupleType t u - (q : ℝ)⁻¹ ^ L| ≤ ε := by
        intro u
        have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hblk := (mem_goodPrefixes.mp ht).2.2 u
        have htyp_eq : tupleType t u = ((blockSet u t).card : ℝ) / (n : ℝ) := by
          rw [tupleType_def, div_eq_inv_mul]; rfl
        rw [htyp_eq]
        have hlo : ((q : ℝ)⁻¹ - ((q : ℝ) - 1) * δ₀) ^ L ≤ ((blockSet u t).card : ℝ) / (n : ℝ) :=
          (le_div_iff₀ hnpos).mpr hblk.1
        have hhi : ((blockSet u t).card : ℝ) / (n : ℝ) ≤ ((q : ℝ)⁻¹ + δ₀) ^ L :=
          (div_le_iff₀ hnpos).mpr hblk.2
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      exact ⟨htyp, fun ω hω ↦ abs_avgRad_sub_fLD_le hqpos hn t hε.le htyp hω⟩

end AbundanceTheorem

end Papers.arxiv_2309_01800
