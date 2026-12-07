module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
John Engbers, David Galvin, and Cliff Smyth (Clifford Smyth),
"Reciprocals of thinned exponential series", arXiv:2303.14057v2 (4-arxiv-submission-2.tex,
2023-03-24), https://arxiv.org/abs/2303.14057v2. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2303_14057.Defs

/-!
# Proofs Using the Run Theorem and Gessel's Stretched Run Theorem

Section 6 and Section 1 ( and `{1, 5, 6, 7}` OGF
witness) of Engbers, Galvin, and Smyth, *"Reciprocals of thinned exponential series"*
([arXiv:2303.14057v2](https://arxiv.org/abs/2303.14057v2), `4-arxiv-submission-2.tex`).

## Main declarations & source correspondence
- Sec. 1,  (ll. 95–104) & witness (ll. 188–191): `gesselOddSet`,
  `gesselEvenSet`, `thinnedExp_gessel_eq_sum`, `thm_Gessel`, `thm_Gessel_thinnedExp`,
  `hasNonnegCoeffs_invOfUnit_thinnedExp_gessel`, `isOddEnded_witness_1567`,
  `coeff_five_invOfUnit_thinnedOgf_1567`.
- Sec. 6 (ll. 1002–1101):
  - Thm 6.1 (, ll. 1002–1015): `thm_run_theorem_ring`,
    `thm_run_theorem`.
  - Cor 6.2 (, ll. 1016–1026): `cor_run_theorem_ring`, `cor_run_theorem`.
  - Thm 6.3 (, ll. 1027–1044): `thm_ogf_reciprocal_ring`,
    `thm_ogf_reciprocal`.
  - Cor 6.4 (, ll. 1045–1051): `ogfSetSeries`,
    `cor_ogf_reciprocal_ring`, `cor_ogf_reciprocal`.
  - Stretched & `r = 2` Run-Theorem proofs of Thm 1.5 & Thm 1.4 (ll. 1069–1101): `thinnedOgf`,
    `runTheoremSetS`, `mem_runTheoremSetS_iff_nStar`, `mem_runTheoremSetS_iff_nStar_pred`,
    `mul_le_of_mem_runTheoremSetS`, `runTheoremSetS_subset_pos`,
    `thinnedOgf_mul_geom_eq_ogfSetSeries`, `allowedRunComps`, `runWeightStretched`,
    `coeff_invOfUnit_thinnedOgf_eq_runWeight`, `thm_odd_endedstretched_via_run_theorem`,
    `thm_odd_ended_via_run_theorem`.
-/
public section
namespace Papers.arxiv_2303_14057
open Combinatorics

/-! ### Theorem 6.1 and Corollary 6.2: Gessel's Run Theorem and Exponential Specialization -/
section RunTheoremSection
/-- Two-sided multiplicative inverse relation between `NSym.completedHSeries a` and the
signed-weight `NSym.completedRSeries` of the ordinary reciprocal of `PowerSeries.mk a`, over any
commutative ring `R`. -/
theorem thm_run_theorem_ring {R : Type*} [CommRing R] {a : ℕ → R} (ha0 : a 0 = 1) :
    let w : ℕ → R := fun n ↦ PowerSeries.coeff n (PowerSeries.invOfUnit (PowerSeries.mk a) 1)
    NSym.completedHSeries a *
        NSym.completedRSeries (fun L ↦ (L.map fun k : ℕ+ ↦ w k.val).prod) = 1 ∧
      NSym.completedRSeries (fun L ↦ (L.map fun k : ℕ+ ↦ w k.val).prod) *
        NSym.completedHSeries a = 1 := by
  intro w; have hc : PowerSeries.constantCoeff (PowerSeries.mk a) = (1 : Rˣ) := by simp [ha0]
  have haw : PowerSeries.mk a * PowerSeries.mk w = 1 := by
    rw [show PowerSeries.mk w = PowerSeries.invOfUnit (PowerSeries.mk a) 1 by ext n; simp [w]]
    exact PowerSeries.mul_invOfUnit (PowerSeries.mk a) 1 hc
  exact ⟨NSym.completedHSeries_mul_completedRSeries_eq_one ha0 haw,
    NSym.completedRSeries_mul_completedHSeries_eq_one ha0 haw⟩
/-- Two-sided multiplicative inverse relation between `NSym.completedHSeries a` and the
`NSym.completedRSeries` weighted by `(PowerSeries.mk a)⁻¹`, over any field `F`. -/
theorem thm_run_theorem {F : Type*} [Field F] {a : ℕ → F} (ha0 : a 0 = 1) :
    let w : ℕ → F := fun n ↦ PowerSeries.coeff n (PowerSeries.mk a)⁻¹
    NSym.completedHSeries a *
        NSym.completedRSeries (fun L ↦ (L.map fun k : ℕ+ ↦ w k.val).prod) = 1 ∧
      NSym.completedRSeries (fun L ↦ (L.map fun k : ℕ+ ↦ w k.val).prod) *
        NSym.completedHSeries a = 1 := by
  have hc : PowerSeries.constantCoeff (PowerSeries.mk a) = (1 : Fˣ) := by simp [ha0]
  simpa only [← PowerSeries.invOfUnit_eq' (PowerSeries.mk a) 1 hc] using thm_run_theorem_ring ha0
/-- Exponential generating function reciprocal `invOfUnit (PowerSeries.egf a) 1` expressed as a
`NSym.betaCount`-weighted sum over compositions, over any commutative `ℚ`-algebra `F`. -/
theorem cor_run_theorem_ring {F : Type*} [CommRing F] [Algebra ℚ F] {a : ℕ → F} (ha0 : a 0 = 1) :
    PowerSeries.invOfUnit (PowerSeries.egf a) 1 = PowerSeries.egf fun n ↦
      ∑ L ∈ NSym.compsOfWeight n,
        (L.map fun k : ℕ+ ↦
          PowerSeries.coeff k.val (PowerSeries.invOfUnit (PowerSeries.mk a) 1)).prod *
            (NSym.betaCount L : F) := by
  have hc : PowerSeries.constantCoeff (PowerSeries.mk a) = (1 : Fˣ) := by simp [ha0]
  let w : ℕ → F := fun n ↦ PowerSeries.coeff n (PowerSeries.invOfUnit (PowerSeries.mk a) 1)
  have haw : PowerSeries.mk a * PowerSeries.mk w = 1 := by
    rw [show PowerSeries.mk w = PowerSeries.invOfUnit (PowerSeries.mk a) 1 by ext n; simp [w]]
    exact PowerSeries.mul_invOfUnit (PowerSeries.mk a) 1 hc
  ext n; rw [NSym.coeff_invOfUnit_egf_eq_sum_betaCount ha0 haw n, PowerSeries.coeff_egf]
/-- Exponential generating function reciprocal `(PowerSeries.egf a)⁻¹` expressed as a
`NSym.betaCount`-weighted sum over compositions, over any characteristic-`0` field `F`. -/
theorem cor_run_theorem {F : Type*} [Field F] [CharZero F] {a : ℕ → F} (ha0 : a 0 = 1) :
    (PowerSeries.egf a)⁻¹ = PowerSeries.egf fun n ↦ ∑ L ∈ NSym.compsOfWeight n,
      (L.map fun k : ℕ+ ↦ PowerSeries.coeff k.val (PowerSeries.mk a)⁻¹).prod *
        (NSym.betaCount L : F) := by
  have hce : PowerSeries.constantCoeff (PowerSeries.egf a) = (1 : Fˣ) := by simp [ha0]
  have hcm : PowerSeries.constantCoeff (PowerSeries.mk a) = (1 : Fˣ) := by simp [ha0]
  rw [← PowerSeries.invOfUnit_eq' (PowerSeries.egf a) 1 hce,
    ← PowerSeries.invOfUnit_eq' (PowerSeries.mk a) 1 hcm, cor_run_theorem_ring ha0]
end RunTheoremSection

/-! ### Theorem 6.3 and Corollary 6.4: Ordinary Generating Function Reciprocals -/
section OgfReciprocal
private lemma exists_list_pnat_of_pos : ∀ {K : List ℕ}, (∀ k ∈ K, 1 ≤ k) →
    ∃ L : List ℕ+, L.map PNat.val = K
  | [], _ => ⟨[], rfl⟩
  | k :: ks, hp => by
    obtain ⟨L, hL⟩ := exists_list_pnat_of_pos fun x hx ↦ hp x (List.mem_cons_of_mem k hx)
    exact ⟨Nat.toPNat k (hp k List.mem_cons_self) :: L,
      by rw [List.map_cons, Nat.toPNat, PNat.mk_coe, hL]⟩
private lemma sum_compsOfWeight_eq_sum_posCompositions {M : Type*} [AddCommMonoid M]
    (n : ℕ) (f : List ℕ → M) :
    ∑ L ∈ NSym.compsOfWeight n, f (L.map PNat.val) =
      ∑ K ∈ Combinatorics.posCompositions n, f K := by
  have himg : (NSym.compsOfWeight n).image (List.map PNat.val) =
      Combinatorics.posCompositions n := by
    ext K; simp only [Finset.mem_image, NSym.mem_compsOfWeight_iff, NSym.compWeight_def,
      Combinatorics.mem_posCompositions_iff]
    refine ⟨fun ⟨L, hs, hK⟩ ↦ ⟨fun k hk ↦ ?_, hK ▸ hs⟩, fun ⟨hp, hs⟩ ↦ ?_⟩
    · rcases List.mem_map.mp (hK ▸ hk) with ⟨p, _, rfl⟩; exact p.pos
    · obtain ⟨L, hL⟩ := exists_list_pnat_of_pos hp; exact ⟨L, by rw [hL, hs], hL⟩
  rw [← himg, Finset.sum_image fun _ _ _ _ h ↦ (List.map_injective_iff.mpr PNat.coe_injective) h]
/-- Signed composition formula for the unit reciprocal `invOfUnit (PowerSeries.mk a) 1` over
any commutative ring `R` with `a 0 = 1`. -/
theorem thm_ogf_reciprocal_ring {R : Type*} [CommRing R] {a : ℕ → R} (ha0 : a 0 = 1) :
    PowerSeries.invOfUnit (PowerSeries.mk a) 1 = PowerSeries.mk fun n ↦
      ∑ L ∈ NSym.compsOfWeight n, (-1 : R) ^ L.length * (L.map fun k : ℕ+ ↦ a k.val).prod := by
  ext n; rw [Combinatorics.coeff_invOfUnit_eq_posCompositionSignedSum (by simp [ha0]) n,
    PowerSeries.coeff_mk, Combinatorics.posCompositionSignedSum_def,
    ← sum_compsOfWeight_eq_sum_posCompositions]
  exact Finset.sum_congr rfl fun L _ ↦ by simp [List.map_map, Function.comp_def]
/-- Signed composition formula for the ordinary reciprocal `(PowerSeries.mk a)⁻¹` over any
field `F` with `a 0 = 1`. -/
theorem thm_ogf_reciprocal {F : Type*} [Field F] {a : ℕ → F} (ha0 : a 0 = 1) :
    (PowerSeries.mk a)⁻¹ = PowerSeries.mk fun n ↦
      ∑ L ∈ NSym.compsOfWeight n, (-1 : F) ^ L.length * (L.map fun k : ℕ+ ↦ a k.val).prod := by
  have hc : PowerSeries.constantCoeff (PowerSeries.mk a) = (1 : Fˣ) := by simp [ha0]
  rw [← PowerSeries.invOfUnit_eq' (PowerSeries.mk a) 1 hc, thm_ogf_reciprocal_ring ha0]
/-- Ordinary generating series `1 - ∑_{s ∈ S} X^s` associated to `S : Set ℕ` over a ring `F`. -/
noncomputable def ogfSetSeries (F : Type*) [Ring F] (S : Set ℕ) : PowerSeries F := by
  classical exact 1 - PowerSeries.mk fun n ↦ if n ∈ S then 1 else 0
theorem ogfSetSeries_def (F : Type*) [Ring F] (S : Set ℕ) :
    ogfSetSeries F S = by classical exact 1 - PowerSeries.mk fun n ↦ if n ∈ S then 1 else 0 := by
  rfl
@[simp, grind =] theorem coeff_ogfSetSeries (F : Type*) [Ring F] (S : Set ℕ) (n : ℕ) :
    PowerSeries.coeff n (ogfSetSeries F S) =
      (if n = 0 then (1 : F) else 0) - by classical exact if n ∈ S then 1 else 0 := by
  rw [ogfSetSeries_def]; classical rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_mk]
/-- When `0 ∉ S`, the constant coefficient of `ogfSetSeries F S` is `1`. -/
theorem constantCoeff_ogfSetSeries_of_notMem_zero {F : Type*} [Ring F] {S : Set ℕ}
    (h0 : 0 ∉ S) : PowerSeries.constantCoeff (ogfSetSeries F S) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_ogfSetSeries]; classical simp [h0]
/-- When `S ⊆ {k : ℕ | 1 ≤ k}`, `ogfSetSeries F S` has coefficient `1` at `0` and `-1` on `S`. -/
theorem coeff_ogfSetSeries_of_subset_pos {F : Type*} [Ring F] {S : Set ℕ}
    (hS : S ⊆ {k : ℕ | 1 ≤ k}) (n : ℕ) : PowerSeries.coeff n (ogfSetSeries F S) =
      by classical exact if n = 0 then 1 else if n ∈ S then -1 else 0 := by
  have h0 : 0 ∉ S := fun h ↦ Nat.not_succ_le_zero 0 (hS h)
  rw [coeff_ogfSetSeries]; classical
  rcases eq_or_ne n 0 with rfl | hn; · simp [h0]
  by_cases hm : n ∈ S <;> simp [hn, hm]
private lemma neg_one_pow_mul_prod_neg_one_ite {R : Type*} [CommRing R] (S : Set ℕ)
    [DecidablePred (· ∈ S)] : ∀ L : List ℕ+,
      (-1 : R) ^ L.length * (L.map fun k : ℕ+ ↦ if k.val ∈ S then (-1 : R) else 0).prod =
        if ∀ k ∈ L, k.val ∈ S then (1 : R) else 0
  | [] => by simp
  | a :: rest => by
    simp only [List.length_cons, List.map_cons, List.prod_cons, pow_succ', List.mem_cons,
      forall_eq_or_imp]
    by_cases ha : a.val ∈ S
    · have ih := neg_one_pow_mul_prod_neg_one_ite (R := R) S rest
      simp only [ha, ↓reduceIte, true_and]; linear_combination (-1 : R) * (-1) * ih
    · simp [ha]
/-- Unit-reciprocal composition count for `ogfSetSeries R S`: over any commutative ring `R`,
for `S ⊆ {k : ℕ | 1 ≤ k}`, `invOfUnit (ogfSetSeries R S) 1` counts compositions of `n` into parts
from `S`. -/
theorem cor_ogf_reciprocal_ring {R : Type*} [CommRing R] {S : Set ℕ} (hS : S ⊆ {k : ℕ | 1 ≤ k}) :
    PowerSeries.invOfUnit (ogfSetSeries R S) 1 = PowerSeries.mk fun n ↦ by
      classical exact (((NSym.compsOfWeight n).filter fun L ↦ ∀ k ∈ L, k.val ∈ S).card : R) := by
  classical
  let a : ℕ → R := fun n ↦ PowerSeries.coeff n (ogfSetSeries R S)
  have ha0 : a 0 = 1 := by dsimp [a]; rw [coeff_ogfSetSeries_of_subset_pos hS]; simp
  rw [show ogfSetSeries R S = PowerSeries.mk a by ext n; simp [a], thm_ogf_reciprocal_ring ha0]
  ext n; simp only [PowerSeries.coeff_mk]
  have hcongr : ∀ L ∈ NSym.compsOfWeight n,
      (-1 : R) ^ L.length * (L.map fun k : ℕ+ ↦ a k.val).prod =
        if ∀ k ∈ L, k.val ∈ S then (1 : R) else 0 := fun L _ ↦ by
    have hmap : (L.map fun k : ℕ+ ↦ a k.val) =
        L.map fun k : ℕ+ ↦ if k.val ∈ S then (-1 : R) else 0 :=
      List.map_congr_left fun k _ ↦ by
        dsimp [a]; rw [coeff_ogfSetSeries_of_subset_pos hS, ite_eq_right k.ne_zero]
    rw [hmap]; exact neg_one_pow_mul_prod_neg_one_ite S L
  rw [Finset.sum_congr rfl hcongr, Finset.sum_boole]
/-- Ordinary reciprocal `(ogfSetSeries F S)⁻¹` over any field `F` for `S ⊆ {k : ℕ | 1 ≤ k}`,
counting compositions of `n` into parts from `S`. -/
theorem cor_ogf_reciprocal {F : Type*} [Field F] {S : Set ℕ} (hS : S ⊆ {k : ℕ | 1 ≤ k}) :
    (ogfSetSeries F S)⁻¹ = PowerSeries.mk fun n ↦ by
      classical exact (((NSym.compsOfWeight n).filter fun L ↦ ∀ k ∈ L, k.val ∈ S).card : F) := by
  have hc : PowerSeries.constantCoeff (ogfSetSeries F S) = (1 : Fˣ) := by
    simpa using constantCoeff_ogfSetSeries_of_notMem_zero (F := F)
      (fun h ↦ Nat.not_succ_le_zero 0 (hS h))
  rw [← PowerSeries.invOfUnit_eq' (ogfSetSeries F S) 1 hc, cor_ogf_reciprocal_ring hS]
end OgfReciprocal

/-! ### Section 6 Run-Theorem Proof of Theorem 1.5 -/
section StretchedRunTheoremProof
/-- The *thinned ordinary generating series* `1 - ∑_{a ∈ A, a ≥ 1} X^a + ∑_{b ∈ B, b ≥ 1} X^b`. -/
noncomputable def thinnedOgf (F : Type*) [Ring F] (A B : Set ℕ) : PowerSeries F := by
  classical exact PowerSeries.mk fun n ↦
    if n = 0 then 1 else (if n ∈ A then (-1 : F) else 0) + (if n ∈ B then 1 else 0)
theorem thinnedOgf_def (F : Type*) [Ring F] (A B : Set ℕ) :
    thinnedOgf F A B = by classical exact PowerSeries.mk fun n ↦
      if n = 0 then 1 else (if n ∈ A then (-1 : F) else 0) + (if n ∈ B then 1 else 0) := by rfl
@[simp, grind =] theorem constantCoeff_thinnedOgf (F : Type*) [Ring F] (A B : Set ℕ) :
    PowerSeries.constantCoeff (thinnedOgf F A B) = 1 := by rw [thinnedOgf_def]; classical simp
/-- Positive-degree coefficient of `thinnedOgf F A B` when `Disjoint A B`. -/
theorem coeff_thinnedOgf_of_disjoint (F : Type*) [Ring F] {A B : Set ℕ}
    (hAB : Disjoint A B) {n : ℕ} (hn : 1 ≤ n) : PowerSeries.coeff n (thinnedOgf F A B) =
      by classical exact if n ∈ A then -1 else if n ∈ B then 1 else 0 := by
  rw [thinnedOgf_def]; classical
  rw [PowerSeries.coeff_mk, ite_eq_right (by omega : n ≠ 0)]
  by_cases hA : n ∈ A; · simp [hA, Set.disjoint_left.mp hAB hA]
  by_cases hB : n ∈ B <;> simp [hA, hB]
/-- `PowerSeries.egf` of the coefficients of `thinnedOgf` equals `PowerSeries.thinnedExp`. -/
theorem egf_coeff_thinnedOgf_eq_thinnedExp (F : Type*) [CommRing F] [Algebra ℚ F] (A B : Set ℕ) :
    PowerSeries.egf (fun n ↦ PowerSeries.coeff n (thinnedOgf F A B)) =
      PowerSeries.thinnedExp F A B := by
  rw [thinnedOgf_def, PowerSeries.thinnedExp_def]
  classical congr 1; ext n; rw [PowerSeries.coeff_mk]
/-- Index set `S` of stretched right-endpoint and non-minimal bottom-shifted block sums used in
the Run-Theorem proof for stretched odd-ended sets. -/
def runTheoremSetS (b r : ℕ) (A B : Set ℕ) : Set ℕ :=
  {s : ℕ | (∃ x, IsStretchedTop b r A B x ∧ s = x + (r - 1) * b) ∨
    (∃ x j, IsStretchedBottom b r A B x ∧ x ≠ b ∧ j ≤ r - 2 ∧ s = x + j * b)}
theorem runTheoremSetS_def (b r : ℕ) (A B : Set ℕ) : runTheoremSetS b r A B =
    {s : ℕ | (∃ x, IsStretchedTop b r A B x ∧ s = x + (r - 1) * b) ∨
      (∃ x j, IsStretchedBottom b r A B x ∧ x ≠ b ∧ j ≤ r - 2 ∧ s = x + j * b)} := by rfl
@[simp, grind =] theorem mem_runTheoremSetS_iff {b r s : ℕ} {A B : Set ℕ} :
    s ∈ runTheoremSetS b r A B ↔ (∃ x, IsStretchedTop b r A B x ∧ s = x + (r - 1) * b) ∨
      (∃ x j, IsStretchedBottom b r A B x ∧ x ≠ b ∧ j ≤ r - 2 ∧ s = x + j * b) := by rfl
/-- Characterization of `runTheoremSetS b r A B` in terms of `nStar b r` and the preimage
`(nStar b r ⁻¹' A, nStar b r ⁻¹' B)`. -/
theorem mem_runTheoremSetS_iff_nStar {b r : ℕ} (hb : 1 ≤ b) (hr : 2 ≤ r) {A B : Set ℕ}
    (hA : A ⊆ stretchedOddSet b r) (hB : B ⊆ stretchedEvenSet b r)
    (hOE : IsStretchedOddEnded b r A B) (s : ℕ) : s ∈ runTheoremSetS b r A B ↔
      (∃ d, isTop (nStar b r ⁻¹' A) (nStar b r ⁻¹' B) d ∧ s = nStar b r (d + 1)) ∨
        (∃ c j, isBottom (nStar b r ⁻¹' A) (nStar b r ⁻¹' B) c ∧ 2 ≤ c ∧ j ≤ r - 2 ∧
          s = nStar b r c + j * b) := by
  have h0 : 0 ∉ A ∪ B := fun h ↦ h.elim
    (fun h0A ↦ absurd (le_of_mem_stretchedOddSet (hA h0A)) (by omega))
    (fun h0B ↦ by
      rcases mem_stretchedEvenSet_iff.mp (hB h0B) with ⟨j, hj, hEq⟩
      exact (Nat.mul_pos (Nat.mul_pos hj (by omega)) hb).ne hEq)
  have hA' := preimage_nStar_subset_oddPosSet hb hr hA
  have hB' := preimage_nStar_subset_evenPosSet hb hr hB
  have hOE' := (isStretchedOddEnded_iff_preimage_nStar hb hr hA hB).mp hOE
  have hkr (k : ℕ) : (k * r + 1) * b + (r - 1) * b = (k + 1) * r * b := by
    rw [← add_mul, add_assoc, show 1 + (r - 1) = r by omega, ← add_one_mul]
  rw [mem_runTheoremSetS_iff]; refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨x, hxTop, rfl⟩
    rcases mem_stretchedOddSet_iff.mp (hA (isStretchedTop_mem_left hb hr hB hOE hxTop)) with
      ⟨k, rfl⟩
    exact ⟨2 * k + 1, by rwa [← isStretchedTop_nStar_iff hb hr h0, nStar_two_mul_add_one],
      by rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, nStar_two_mul, hkr]⟩
  · rintro ⟨d, hdTop, rfl⟩
    rcases mem_oddPosSet_iff.mp (hA' (isTop_mem_left hB' hOE' hdTop)) with ⟨k, rfl⟩
    exact ⟨nStar b r (2 * k + 1), (isStretchedTop_nStar_iff hb hr h0 _).mpr hdTop,
      by rw [nStar_two_mul_add_one, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, nStar_two_mul, hkr]⟩
  · rintro ⟨x, j, hxBot, hxb, hj, rfl⟩
    rcases mem_stretchedOddSet_iff.mp (hA (isStretchedBottom_mem_left hb hr hB hOE hxBot)) with
      ⟨k, rfl⟩
    have hk0 : k ≠ 0 := fun h ↦ hxb (by simp [h])
    exact ⟨2 * k + 1, j, by rwa [← isStretchedBottom_nStar_iff hb hr, nStar_two_mul_add_one],
      by omega, hj, by rw [nStar_two_mul_add_one]⟩
  · rintro ⟨c, j, hcBot, hc2, hj, rfl⟩
    exact ⟨nStar b r c, j, (isStretchedBottom_nStar_iff hb hr A B c).mpr hcBot,
      fun hEq ↦ (strictMono_nStar hb hr (by omega : 1 < c)).ne' (by rwa [nStar_one]), hj, rfl⟩
/-- Shifted `nStar b r (c - 1) + j * b` (`1 ≤ j ≤ r - 1`) characterization of
`runTheoremSetS b r A B`. -/
theorem mem_runTheoremSetS_iff_nStar_pred {b r : ℕ} (hb : 1 ≤ b) (hr : 2 ≤ r) {A B : Set ℕ}
    (hA : A ⊆ stretchedOddSet b r) (hB : B ⊆ stretchedEvenSet b r)
    (hOE : IsStretchedOddEnded b r A B) (s : ℕ) : s ∈ runTheoremSetS b r A B ↔
      (∃ d, isTop (nStar b r ⁻¹' A) (nStar b r ⁻¹' B) d ∧ s = nStar b r (d + 1)) ∨
        (∃ c j, isBottom (nStar b r ⁻¹' A) (nStar b r ⁻¹' B) c ∧ 2 ≤ c ∧ 1 ≤ j ∧ j ≤ r - 1 ∧
          s = nStar b r (c - 1) + j * b) := by
  have hA' := preimage_nStar_subset_oddPosSet hb hr hA
  have hB' := preimage_nStar_subset_evenPosSet hb hr hB
  have hOE' := (isStretchedOddEnded_iff_preimage_nStar hb hr hA hB).mp hOE
  rw [mem_runTheoremSetS_iff_nStar hb hr hA hB hOE]; refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨c, j, hcBot, hc2, hj, rfl⟩
    rcases mem_oddPosSet_iff.mp (hA' (isBottom_mem_left hB' hOE' hcBot)) with ⟨k, rfl⟩
    refine ⟨2 * k + 1, j + 1, hcBot, hc2, by omega, by omega, ?_⟩
    rw [show 2 * k + 1 - 1 = 2 * k by omega, nStar_two_mul, nStar_two_mul_add_one]; ring
  · rintro ⟨c, j, hcBot, hc2, hj1, hjr, rfl⟩
    rcases mem_oddPosSet_iff.mp (hA' (isBottom_mem_left hB' hOE' hcBot)) with ⟨k, rfl⟩
    refine ⟨2 * k + 1, j - 1, hcBot, hc2, by omega, ?_⟩
    rw [show 2 * k + 1 - 1 = 2 * k by omega, nStar_two_mul, nStar_two_mul_add_one,
      ← add_mul, ← add_mul, show k * r + j = k * r + 1 + (j - 1) by omega]
/-- Every element of `runTheoremSetS b r A B` is `≥ r * b` under stretched odd-endedness. -/
theorem mul_le_of_mem_runTheoremSetS {b r : ℕ} (hb : 1 ≤ b) (hr : 2 ≤ r) {A B : Set ℕ}
    (hA : A ⊆ stretchedOddSet b r) (hB : B ⊆ stretchedEvenSet b r)
    (hOE : IsStretchedOddEnded b r A B) {s : ℕ} (hs : s ∈ runTheoremSetS b r A B) :
    r * b ≤ s := by
  rcases mem_runTheoremSetS_iff.mp hs with ⟨x, hxTop, rfl⟩ | ⟨x, j, hxBot, hxb, _, rfl⟩
  · have := le_of_mem_stretchedOddSet (hA (isStretchedTop_mem_left hb hr hB hOE hxTop))
    have : b + (r - 1) * b = r * b := by rw [← one_add_mul, show 1 + (r - 1) = r by omega]
    omega
  · rcases mem_stretchedOddSet_iff.mp (hA (isStretchedBottom_mem_left hb hr hB hOE hxBot)) with
      ⟨k, rfl⟩
    have : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ hxb (by simp [hk0])
    exact le_trans (Nat.mul_le_mul_right b (by nlinarith)) (Nat.le_add_right _ _)
/-- Every element of `runTheoremSetS b r A B` is positive (`S ⊆ {k : ℕ | 1 ≤ k}`). -/
theorem runTheoremSetS_subset_pos {b r : ℕ} (hb : 1 ≤ b) (hr : 2 ≤ r) {A B : Set ℕ}
    (hA : A ⊆ stretchedOddSet b r) (hB : B ⊆ stretchedEvenSet b r)
    (hOE : IsStretchedOddEnded b r A B) : runTheoremSetS b r A B ⊆ {k : ℕ | 1 ≤ k} := fun _ hs ↦
  le_trans (Nat.mul_pos (by omega) hb) (mul_le_of_mem_runTheoremSetS hb hr hA hB hOE hs)
private lemma dvd_of_mem_runTheoremSetS {b r : ℕ} {A B : Set ℕ}
    (hA : A ⊆ stretchedOddSet b r) (hB : B ⊆ stretchedEvenSet b r) {s : ℕ}
    (hs : s ∈ runTheoremSetS b r A B) : b ∣ s := by
  have hdvd (x : ℕ) (hx : x ∈ A ∪ B) : b ∣ x := hx.elim
    (fun hxA ↦ by
      rcases mem_stretchedOddSet_iff.mp (hA hxA) with ⟨k, rfl⟩; exact dvd_mul_left b _)
    (fun hxB ↦ by
      rcases mem_stretchedEvenSet_iff.mp (hB hxB) with ⟨k, _, rfl⟩; exact dvd_mul_left b _)
  rcases mem_runTheoremSetS_iff.mp hs with ⟨x, hxTop, rfl⟩ | ⟨x, _, hxBot, _, _, rfl⟩ <;>
    exact dvd_add (hdvd x ‹x ∈ A ∪ B ∧ _›.1) (dvd_mul_left b _)
private lemma coeff_mul_X_pow {R : Type*} [Semiring R] (f : PowerSeries R) (d n : ℕ) :
    PowerSeries.coeff n (f * PowerSeries.X ^ d) =
      if d ≤ n then PowerSeries.coeff (n - d) f else 0 := by
  rw [PowerSeries.coeff_mul]; by_cases hdn : d ≤ n
  · rw [ite_eq_left hdn, Finset.sum_eq_single (n - d, d)]
    · simp [PowerSeries.coeff_X_pow]
    · intro p hp hne; have := Finset.mem_antidiagonal.mp hp
      simp [PowerSeries.coeff_X_pow, show p.2 ≠ d from fun h ↦ hne (Prod.ext (by omega) h)]
    · exact fun h ↦ absurd (Finset.mem_antidiagonal.mpr (Nat.sub_add_cancel hdn)) h
  · rw [ite_eq_right hdn]; exact Finset.sum_eq_zero fun p hp ↦ by
      have := Finset.mem_antidiagonal.mp hp; simp [PowerSeries.coeff_X_pow, show p.2 ≠ d by omega]
private lemma coeff_thinnedOgf_not_dvd {F : Type*} [Ring F] {b r : ℕ} {A B : Set ℕ}
    (hA : A ⊆ stretchedOddSet b r) (hB : B ⊆ stretchedEvenSet b r) {k : ℕ}
    (hk : ¬ b ∣ k) : PowerSeries.coeff k (thinnedOgf F A B) = 0 := by
  have hkA : k ∉ A := fun h ↦ by
    rcases mem_stretchedOddSet_iff.mp (hA h) with ⟨j, rfl⟩; exact hk (dvd_mul_left b _)
  have hkB : k ∉ B := fun h ↦ by
    rcases mem_stretchedEvenSet_iff.mp (hB h) with ⟨j, _, rfl⟩; exact hk (dvd_mul_left b _)
  rw [thinnedOgf_def]; classical simp [show k ≠ 0 from fun h ↦ hk (h ▸ dvd_zero b), hkA, hkB]
private lemma coeff_thinnedOgf_mul_b_of_mod_ge_two {F : Type*} [Ring F] {b r : ℕ} (hb : 1 ≤ b)
    (hr : 2 ≤ r) {A B : Set ℕ} (hA : A ⊆ stretchedOddSet b r) (hB : B ⊆ stretchedEvenSet b r)
    {t : ℕ} (ht : 2 ≤ t % r) : PowerSeries.coeff (t * b) (thinnedOgf F A B) = 0 := by
  have htb0 : t * b ≠ 0 :=
    (Nat.mul_pos (by by_contra h; simp [Nat.eq_zero_of_not_pos h] at ht) hb).ne'
  have htbA : t * b ∉ A := fun h ↦ by
    rcases mem_stretchedOddSet_iff.mp (hA h) with ⟨k, hEq⟩
    rw [Nat.eq_of_mul_eq_mul_right hb hEq, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt (by omega : 1 < r)] at ht; omega
  have htbB : t * b ∉ B := fun h ↦ by
    rcases mem_stretchedEvenSet_iff.mp (hB h) with ⟨k, _, hEq⟩
    rw [Nat.eq_of_mul_eq_mul_right hb hEq, Nat.mul_mod_left] at ht; omega
  rw [thinnedOgf_def]; classical simp [htb0, htbA, htbB]
private lemma mul_mem_runTheoremSetS_zero_mod_iff {b r : ℕ} (hb : 1 ≤ b) (hr : 2 ≤ r)
    {A B : Set ℕ} (hA : A ⊆ stretchedOddSet b r) (hB : B ⊆ stretchedEvenSet b r)
    (hOE : IsStretchedOddEnded b r A B) {q : ℕ} (hq : 1 ≤ q) :
    q * r * b ∈ runTheoremSetS b r A B ↔ ((q - 1) * r + 1) * b ∈ A ∧ q * r * b ∉ B := by
  have hA' := preimage_nStar_subset_oddPosSet hb hr hA
  have hB' := preimage_nStar_subset_evenPosSet hb hr hB
  have hOE' := (isStretchedOddEnded_iff_preimage_nStar hb hr hA hB).mp hOE
  rw [mem_runTheoremSetS_iff_nStar hb hr hA hB hOE]; refine ⟨?_, fun ⟨hxA, hnotB⟩ ↦ ?_⟩
  · rintro (⟨d, hdTop, hEq⟩ | ⟨c, j, hcBot, _, hj, hEq⟩)
    · rcases mem_oddPosSet_iff.mp (hA' (isTop_mem_left hB' hOE' hdTop)) with ⟨k, rfl⟩
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, nStar_two_mul] at hEq
      have hkq : k = q - 1 := by
        have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < r) (Nat.eq_of_mul_eq_mul_right hb hEq)
        omega
      subst k; rcases isTop_iff.mp hdTop with ⟨_, _, hnB⟩
      exact ⟨by simpa [Set.mem_preimage] using isTop_mem_left hB' hOE' hdTop,
        by simpa [Set.mem_preimage, show 2 * (q - 1) + 1 + 1 = 2 * q by omega] using hnB⟩
    · rcases mem_oddPosSet_iff.mp (hA' (isBottom_mem_left hB' hOE' hcBot)) with ⟨k, rfl⟩
      rw [nStar_two_mul_add_one, ← add_mul] at hEq
      have hmod := congrArg (· % r) (Nat.eq_of_mul_eq_mul_right hb hEq)
      rw [Nat.mul_mod_left, add_assoc, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt (by omega : 1 + j < r)] at hmod; omega
  · refine Or.inl ⟨2 * (q - 1) + 1, isTop_iff.mpr ⟨Or.inl (by simpa [Set.mem_preimage]),
      fun hA2 ↦ absurd (hA' hA2)
        (by rw [mem_oddPosSet_iff, Nat.not_odd_iff_even]; exact ⟨q, by omega⟩),
      by simpa [Set.mem_preimage, show 2 * (q - 1) + 1 + 1 = 2 * q by omega] using hnotB⟩, ?_⟩
    rw [show 2 * (q - 1) + 1 + 1 = 2 * q by omega, nStar_two_mul]
private lemma mul_mem_runTheoremSetS_pos_mod_iff {b r : ℕ} (hb : 1 ≤ b) (hr : 2 ≤ r)
    {A B : Set ℕ} (hA : A ⊆ stretchedOddSet b r) (hB : B ⊆ stretchedEvenSet b r)
    (hOE : IsStretchedOddEnded b r A B) {q rem : ℕ} (hrem1 : 1 ≤ rem) (hremr : rem < r) :
    (q * r + rem) * b ∈ runTheoremSetS b r A B ↔
      1 ≤ q ∧ (q * r + 1) * b ∈ A ∧ q * r * b ∉ B := by
  have hA' := preimage_nStar_subset_oddPosSet hb hr hA
  have hB' := preimage_nStar_subset_evenPosSet hb hr hB
  have hOE' := (isStretchedOddEnded_iff_preimage_nStar hb hr hA hB).mp hOE
  rw [mem_runTheoremSetS_iff_nStar hb hr hA hB hOE]; refine ⟨?_, fun ⟨hq1, hxA, hnotB⟩ ↦ ?_⟩
  · rintro (⟨d, hdTop, hEq⟩ | ⟨c, j, hcBot, hc2, hj, hEq⟩)
    · rcases mem_oddPosSet_iff.mp (hA' (isTop_mem_left hB' hOE' hdTop)) with ⟨k, rfl⟩
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, nStar_two_mul] at hEq
      have hmod := congrArg (· % r) (Nat.eq_of_mul_eq_mul_right hb hEq)
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hremr, Nat.mul_mod_left] at hmod; omega
    · rcases mem_oddPosSet_iff.mp (hA' (isBottom_mem_left hB' hOE' hcBot)) with ⟨k, rfl⟩
      rw [nStar_two_mul_add_one, ← add_mul] at hEq
      have h1 := Nat.eq_of_mul_eq_mul_right hb hEq
      have hrem_eq : rem = 1 + j := by
        have hmod := congrArg (· % r) h1
        rwa [Nat.mul_add_mod_self_right, add_assoc, Nat.mul_add_mod_self_right,
          Nat.mod_eq_of_lt hremr, Nat.mod_eq_of_lt (by omega : 1 + j < r)] at hmod
      have hkq : k = q := Nat.eq_of_mul_eq_mul_right (by omega : 0 < r) (by omega)
      subst k; rcases isBottom_iff.mp hcBot with ⟨_, _, hbot⟩
      exact ⟨by omega, by simpa [Set.mem_preimage] using isBottom_mem_left hB' hOE' hcBot,
        by simpa [Set.mem_preimage] using (hbot.resolve_left (by omega)).2⟩
  · refine Or.inr ⟨2 * q + 1, rem - 1, isBottom_iff.mpr ⟨Or.inl (by simpa [Set.mem_preimage]),
      by omega, Or.inr ⟨fun hA0 ↦ absurd (hA' hA0)
        (by rw [mem_oddPosSet_iff, Nat.not_odd_iff_even]; exact ⟨q, by omega⟩),
        by simpa [Set.mem_preimage] using hnotB⟩⟩, by omega, by omega, ?_⟩
    rw [nStar_two_mul_add_one, ← add_mul, show q * r + 1 + (rem - 1) = q * r + rem by omega]
/-- Polynomial multiplier identity: for stretched odd-ended `(A, B)` with `b ∈ A`, multiplying
`thinnedOgf F A B` by `∑ j < r, X^(j * b)` equals `ogfSetSeries F (runTheoremSetS b r A B)`. -/
theorem thinnedOgf_mul_geom_eq_ogfSetSeries (F : Type*) [CommRing F] {b r : ℕ}
    (hb : 1 ≤ b) (hr : 2 ≤ r) {A B : Set ℕ}
    (hA : A ⊆ stretchedOddSet b r) (hB : B ⊆ stretchedEvenSet b r)
    (hbA : b ∈ A) (hOE : IsStretchedOddEnded b r A B) :
    thinnedOgf F A B * (∑ j ∈ Finset.range r, PowerSeries.X ^ (j * b)) =
      ogfSetSeries F (runTheoremSetS b r A B) := by
  classical
  have hdisjO := disjoint_stretchedOddSet_stretchedEvenSet hb hr
  have hdisj : Disjoint A B := hdisjO.mono hA hB
  have hSpos := runTheoremSetS_subset_pos hb hr hA hB hOE
  have hOE_iff := (isStretchedOddEnded_iff_even_pred_succ hb hr hA hB).mp hOE
  ext n; rw [Finset.mul_sum, map_sum, coeff_ogfSetSeries_of_subset_pos hSpos]
  simp_rw [coeff_mul_X_pow]
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [ite_eq_left rfl, Finset.sum_eq_single 0]
    · simp
    · exact fun j _ hj0 ↦ ite_eq_right (not_le_of_gt (Nat.mul_pos (Nat.pos_of_ne_zero hj0) hb))
    · exact fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h
  · rw [ite_eq_right hn0]; by_cases hdvd : b ∣ n
    · rcases hdvd with ⟨m, rfl⟩
      have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 ↦ hn0 (by simp [hm0])
      have hstep (j : ℕ) : (if b * j ≤ b * m then
          PowerSeries.coeff (b * m - b * j) (thinnedOgf F A B) else 0) =
          if j ≤ m then PowerSeries.coeff ((m - j) * b) (thinnedOgf F A B) else 0 := by
        by_cases hjm : j ≤ m
        · rw [ite_eq_left (Nat.mul_le_mul_left b hjm), ite_eq_left hjm,
            show b * m - b * j = (m - j) * b by rw [← Nat.mul_sub_left_distrib, mul_comm]]
        · rw [ite_eq_right (not_le.mpr (Nat.mul_lt_mul_of_pos_left (not_le.mp hjm) hb)),
            ite_eq_right hjm]
      simp_rw [mul_comm _ b, hstep]; rw [mul_comm b m]
      obtain ⟨q, rem, hrem_lt, rfl⟩ : ∃ q rem, rem < r ∧ m = q * r + rem :=
        ⟨m / r, m % r, Nat.mod_lt m (by omega),
          by rw [mul_comm]; exact (Nat.div_add_mod m r).symm⟩
      rcases eq_or_ne rem 0 with rfl | hrem_ne
      · have hq1 : 1 ≤ q := by rw [add_zero] at hm_pos; nlinarith
        have hqr : r ≤ q * r := Nat.le_mul_of_pos_left r hq1
        have hqr_sub : (q - 1) * r + r = q * r := by rw [← add_one_mul, Nat.sub_add_cancel hq1]
        rw [add_zero, mul_mem_runTheoremSetS_zero_mod_iff hb hr hA hB hOE hq1,
          ← Finset.sum_subset (Finset.insert_subset (Finset.mem_range.mpr (by omega))
            (Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr (by omega : r - 1 < r))))]
        · rw [Finset.sum_pair (by omega : 0 ≠ r - 1), ite_eq_left (Nat.zero_le _),
            ite_eq_left (by omega : r - 1 ≤ q * r), Nat.sub_zero,
            show q * r - (r - 1) = (q - 1) * r + 1 by omega,
            coeff_thinnedOgf_of_disjoint F hdisj (Nat.mul_pos (by omega) hb),
            coeff_thinnedOgf_of_disjoint F hdisj (Nat.mul_pos (by omega) hb),
            ite_eq_right (fun h ↦ Set.disjoint_left.mp hdisjO (hA h) ⟨q, hq1, rfl⟩)]
          have hnotB1 : ((q - 1) * r + 1) * b ∉ B := fun h ↦
            Set.disjoint_left.mp hdisjO ⟨q - 1, rfl⟩ (hB h)
          by_cases hB0 : q * r * b ∈ B
          · have hp := (hOE_iff (q * r * b) hB0).1
            rw [← Nat.sub_mul, show q * r - (r - 1) = (q - 1) * r + 1 by omega] at hp
            simp [hB0, hp]
          · by_cases hA1 : ((q - 1) * r + 1) * b ∈ A <;> simp [hB0, hA1, hnotB1]
        · intro j hj hnot; have hj_lt := Finset.mem_range.mp hj
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          rw [ite_eq_left (by omega : j ≤ q * r)]
          refine coeff_thinnedOgf_mul_b_of_mod_ge_two hb hr hA hB ?_
          rw [show q * r - j = (q - 1) * r + (r - j) by omega, Nat.mul_add_mod_self_right,
            Nat.mod_eq_of_lt (by omega : r - j < r)]; omega
      · have hrem1 : 1 ≤ rem := Nat.pos_of_ne_zero hrem_ne
        rw [mul_mem_runTheoremSetS_pos_mod_iff hb hr hA hB hOE hrem1 hrem_lt,
          ← Finset.sum_subset (Finset.insert_subset (a := rem - 1)
            (Finset.mem_range.mpr (by omega))
            (Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr hrem_lt)))]
        · rw [Finset.sum_pair (by omega : rem - 1 ≠ rem),
            ite_eq_left (by omega : rem - 1 ≤ q * r + rem),
            ite_eq_left (by omega : rem ≤ q * r + rem),
            show q * r + rem - (rem - 1) = q * r + 1 by omega,
            show q * r + rem - rem = q * r by omega]
          rcases eq_or_ne q 0 with rfl | hq0
          · rw [ite_eq_right (fun h ↦ absurd h.1 (by decide))]
            simp only [zero_mul, zero_add, one_mul, constantCoeff_thinnedOgf,
              PowerSeries.coeff_zero_eq_constantCoeff]
            rw [coeff_thinnedOgf_of_disjoint F hdisj hb, ite_eq_left hbA]; ring
          · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
            rw [coeff_thinnedOgf_of_disjoint F hdisj (Nat.mul_pos (by omega) hb),
              coeff_thinnedOgf_of_disjoint F hdisj (Nat.mul_pos (by nlinarith) hb),
              ite_eq_right (fun h ↦ Set.disjoint_left.mp hdisjO (hA h) ⟨q, hq1, rfl⟩)]
            have hnotB1 : (q * r + 1) * b ∉ B := fun h ↦
              Set.disjoint_left.mp hdisjO ⟨q, rfl⟩ (hB h)
            by_cases hB0 : q * r * b ∈ B
            · have hp := (hOE_iff (q * r * b) hB0).2
              rw [show q * r * b + b = (q * r + 1) * b by ring] at hp; simp [hq1, hB0, hp]
            · by_cases hA1 : (q * r + 1) * b ∈ A <;> simp [hq1, hB0, hA1, hnotB1]
        · intro j hj hnot; have hj_lt := Finset.mem_range.mp hj
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          by_cases hjm : j ≤ q * r + rem
          · rw [ite_eq_left hjm]; refine coeff_thinnedOgf_mul_b_of_mod_ge_two hb hr hA hB ?_
            by_cases hjrem : j < rem - 1
            · rw [show q * r + rem - j = q * r + (rem - j) by omega, Nat.mul_add_mod_self_right,
                Nat.mod_eq_of_lt (by omega : rem - j < r)]; omega
            · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero fun hq0 ↦ by
                rw [hq0, zero_mul, zero_add] at hjm; omega
              have hqr_sub : (q - 1) * r + r = q * r := by
                rw [← add_one_mul, Nat.sub_add_cancel hq1]
              rw [show q * r + rem - j = (q - 1) * r + (r + rem - j) by omega,
                Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : r + rem - j < r)]; omega
          · rw [ite_eq_right hjm]
    · rw [ite_eq_right fun hs ↦ hdvd (dvd_of_mem_runTheoremSetS hA hB hs)]
      refine Finset.sum_eq_zero fun j _ ↦ ?_; split_ifs with hjn
      · exact coeff_thinnedOgf_not_dvd hA hB fun hsub ↦
          hdvd (by simpa [Nat.sub_add_cancel hjn] using dvd_add hsub (dvd_mul_left b j))
      · rfl
/-- Allowable compositions of `n` whose tail parts belong to `runTheoremSetS b r A B` and
whose optional head part lies in `runTheoremSetS b r A B` or `{j * b | 1 ≤ j < r}`. -/
noncomputable def allowedRunComps (b r : ℕ) (A B : Set ℕ) (n : ℕ) : Finset (List ℕ+) := by
  classical exact (NSym.compsOfWeight n).filter fun L ↦
    (∀ k ∈ L.tail, k.val ∈ runTheoremSetS b r A B) ∧
      ∀ k ∈ L.head?, k.val ∈ runTheoremSetS b r A B ∨ ∃ j, 1 ≤ j ∧ j < r ∧ k.val = j * b
theorem allowedRunComps_def (b r : ℕ) (A B : Set ℕ) (n : ℕ) : allowedRunComps b r A B n = by
    classical exact (NSym.compsOfWeight n).filter fun L ↦
      (∀ k ∈ L.tail, k.val ∈ runTheoremSetS b r A B) ∧
        ∀ k ∈ L.head?, k.val ∈ runTheoremSetS b r A B ∨
          ∃ j, 1 ≤ j ∧ j < r ∧ k.val = j * b := by rfl
@[simp, grind =] theorem mem_allowedRunComps_iff {b r n : ℕ} {A B : Set ℕ} {L : List ℕ+} :
    L ∈ allowedRunComps b r A B n ↔
      NSym.compWeight L = n ∧ (∀ k ∈ L.tail, k.val ∈ runTheoremSetS b r A B) ∧
        ∀ k ∈ L.head?, k.val ∈ runTheoremSetS b r A B ∨
          ∃ j, 1 ≤ j ∧ j < r ∧ k.val = j * b := by
  rw [allowedRunComps_def]; classical simp [NSym.mem_compsOfWeight_iff]
/-- Combinatorial run weight `w_n` counting `allowedRunComps b r A B n`. -/
noncomputable def runWeightStretched (b r : ℕ) (A B : Set ℕ) (n : ℕ) : ℕ :=
  (allowedRunComps b r A B n).card
theorem runWeightStretched_def (b r : ℕ) (A B : Set ℕ) (n : ℕ) :
    runWeightStretched b r A B n = (allowedRunComps b r A B n).card := by rfl
@[simp, grind =] theorem runWeightStretched_zero (b r : ℕ) (A B : Set ℕ) :
    runWeightStretched b r A B 0 = 1 := by
  have h : allowedRunComps b r A B 0 = {[]} := by
    ext L; simp only [mem_allowedRunComps_iff, Finset.mem_singleton, NSym.compWeight_eq_zero_iff]
    exact ⟨And.left, fun hL ↦ by subst hL; simp⟩
  rw [runWeightStretched_def, h, Finset.card_singleton]
private lemma runWeightStretched_eq_sum_range {b r : ℕ} (hb : 1 ≤ b) (hr : 2 ≤ r) {A B : Set ℕ}
    [DecidablePred (· ∈ runTheoremSetS b r A B)]
    (hA : A ⊆ stretchedOddSet b r) (hB : B ⊆ stretchedEvenSet b r)
    (hOE : IsStretchedOddEnded b r A B) (n : ℕ) :
    runWeightStretched b r A B n = ∑ j ∈ Finset.range r, if j * b ≤ n then
      ((NSym.compsOfWeight (n - j * b)).filter fun L ↦
        ∀ k ∈ L, k.val ∈ runTheoremSetS b r A B).card else 0 := by
  let S := runTheoremSetS b r A B
  let lead : List ℕ+ → ℕ | [] => 0 | c :: _ => if c.val < r * b then c.val / b else 0
  have hmaps : ∀ L ∈ allowedRunComps b r A B n, lead L ∈ Finset.range r := fun L hL ↦ by
    rw [Finset.mem_range]; rcases L with _ | ⟨c, rest⟩; · dsimp [lead]; omega
    dsimp [lead]; split_ifs with hlt
    · rcases (mem_allowedRunComps_iff.mp hL).2.2 c (by simp) with hcS | ⟨j, _, hjr, hcj⟩
      · exact absurd (mul_le_of_mem_runTheoremSetS hb hr hA hB hOE hcS) (not_le_of_gt hlt)
      · rwa [hcj, Nat.mul_div_cancel _ hb]
    · omega
  have hpos_decomp {L : List ℕ+} {j : ℕ} (hL : L ∈ allowedRunComps b r A B n) (hj0 : j ≠ 0)
      (hlead : lead L = j) : ∃ rest, NSym.compWeight rest + j * b = n ∧
        (∀ k ∈ rest, k.val ∈ S) ∧
        L = Nat.toPNat (j * b) (Nat.mul_pos (Nat.pos_of_ne_zero hj0) hb) :: rest := by
    rcases mem_allowedRunComps_iff.mp hL with ⟨hw, htail, hhead⟩
    rcases L with _ | ⟨c, rest⟩; · exact absurd hlead.symm hj0
    dsimp [lead] at hlead
    have hlt : c.val < r * b := by by_contra h; rw [ite_eq_right h] at hlead; exact hj0 hlead.symm
    rw [ite_eq_left hlt] at hlead
    rcases hhead c (by simp) with hcS | ⟨j', _, _, hcj'⟩
    · exact absurd (mul_le_of_mem_runTheoremSetS hb hr hA hB hOE hcS) (not_le_of_gt hlt)
    · rw [hcj', Nat.mul_div_cancel _ hb] at hlead; subst j'
      exact ⟨rest, by rw [NSym.compWeight_cons, hcj'] at hw; omega, htail,
        congrArg (· :: rest) (PNat.eq (by simp [Nat.toPNat, hcj']))⟩
  rw [runWeightStretched_def, Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjr : j < r := Finset.mem_range.mp hj
  rcases eq_or_ne j 0 with rfl | hj0
  · simp only [zero_mul, Nat.zero_le, ↓reduceIte, Nat.sub_zero]; congr 1; ext L
    simp only [Finset.mem_filter, mem_allowedRunComps_iff, NSym.mem_compsOfWeight_iff]
    rcases L with _ | ⟨c, rest⟩; · simp [lead]
    simp only [lead, List.tail_cons, List.head?_cons, Option.mem_def, Option.some.injEq,
      forall_eq', List.mem_cons, forall_eq_or_imp]
    refine ⟨fun ⟨⟨hw, htail, hhead⟩, h0⟩ ↦ ⟨hw, hhead.resolve_right ?_, htail⟩,
      fun ⟨hw, hcS, htail⟩ ↦ ⟨⟨hw, htail, Or.inl hcS⟩,
        ite_eq_right (not_lt_of_ge (mul_le_of_mem_runTheoremSetS hb hr hA hB hOE hcS))⟩⟩
    rintro ⟨j', hj'1, hj'r, hcj'⟩
    rw [ite_eq_left (hcj' ▸ Nat.mul_lt_mul_of_pos_right hj'r hb), hcj',
      Nat.mul_div_cancel _ hb] at h0; omega
  · by_cases hjn : j * b ≤ n
    · rw [ite_eq_left hjn]
      let p : ℕ+ := Nat.toPNat (j * b) (Nat.mul_pos (Nat.pos_of_ne_zero hj0) hb)
      have hp : p.val = j * b := by simp [p, Nat.toPNat]
      have hfib : (allowedRunComps b r A B n).filter (fun L ↦ lead L = j) =
          ((NSym.compsOfWeight (n - j * b)).filter fun rest ↦ ∀ k ∈ rest, k.val ∈ S).image
            (List.cons p) := by
        ext L; simp only [Finset.mem_filter, Finset.mem_image, NSym.mem_compsOfWeight_iff]
        refine ⟨fun ⟨hL, hl⟩ ↦ ?_, ?_⟩
        · obtain ⟨rest, hw, htail, hEq⟩ := hpos_decomp hL hj0 hl
          exact ⟨rest, ⟨by omega, htail⟩, hEq.symm⟩
        · rintro ⟨rest, ⟨hw, htail⟩, rfl⟩
          refine ⟨mem_allowedRunComps_iff.mpr
            ⟨by rw [NSym.compWeight_cons, hp, hw, Nat.add_sub_cancel' hjn], htail, ?_⟩, ?_⟩
          · intro k hk; rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hk; subst hk
            exact Or.inr ⟨j, Nat.pos_of_ne_zero hj0, hjr, hp⟩
          · dsimp [lead]; rw [hp, ite_eq_left (Nat.mul_lt_mul_of_pos_right hjr hb),
              Nat.mul_div_cancel _ hb]
      rw [hfib, Finset.card_image_of_injective _ fun _ _ h ↦ (List.cons.inj h).2]
    · rw [ite_eq_right hjn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro L hL hl; obtain ⟨_, hw, _, _⟩ := hpos_decomp hL hj0 hl; omega
/-- Reciprocal coefficient formula: for stretched odd-ended `(A, B)` with `b ∈ A`, the `n`-th
coefficient of `invOfUnit (thinnedOgf F A B) 1` equals `runWeightStretched b r A B n`. -/
theorem coeff_invOfUnit_thinnedOgf_eq_runWeight (F : Type*) [CommRing F] {b r : ℕ}
    (hb : 1 ≤ b) (hr : 2 ≤ r) {A B : Set ℕ}
    (hA : A ⊆ stretchedOddSet b r) (hB : B ⊆ stretchedEvenSet b r)
    (hbA : b ∈ A) (hOE : IsStretchedOddEnded b r A B) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.invOfUnit (thinnedOgf F A B) 1) =
      (runWeightStretched b r A B n : F) := by
  classical
  let G := thinnedOgf F A B
  let P : PowerSeries F := ∑ j ∈ Finset.range r, PowerSeries.X ^ (j * b)
  let Q := ogfSetSeries F (runTheoremSetS b r A B)
  have hSpos := runTheoremSetS_subset_pos hb hr hA hB hOE
  have hGP : G * P = Q := thinnedOgf_mul_geom_eq_ogfSetSeries F hb hr hA hB hbA hOE
  have hG0 : PowerSeries.constantCoeff G = (1 : Fˣ) := by simp [G]
  have hQ0 : PowerSeries.constantCoeff Q = (1 : Fˣ) := by
    simpa [Q] using constantCoeff_ogfSetSeries_of_notMem_zero (F := F)
      (fun h ↦ Nat.not_succ_le_zero 0 (hSpos h))
  have hinv : PowerSeries.invOfUnit G 1 = P * PowerSeries.invOfUnit Q 1 := by
    calc PowerSeries.invOfUnit G 1
      _ = PowerSeries.invOfUnit G 1 * (Q * PowerSeries.invOfUnit Q 1) := by
          rw [PowerSeries.mul_invOfUnit Q 1 hQ0, mul_one]
      _ = (PowerSeries.invOfUnit G 1 * G) * (P * PowerSeries.invOfUnit Q 1) := by rw [← hGP]; ring
      _ = P * PowerSeries.invOfUnit Q 1 := by rw [PowerSeries.invOfUnit_mul G 1 hG0, one_mul]
  rw [hinv, Finset.sum_mul, map_sum, runWeightStretched_eq_sum_range hb hr hA hB hOE n,
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm (PowerSeries.X ^ (j * b)), coeff_mul_X_pow]; split_ifs with hjn
  · rw [cor_ogf_reciprocal_ring hSpos, PowerSeries.coeff_mk]
  · simp
private lemma sum_compsOfWeight_betaCount_eq_sum_perm {M : Type*} [CommSemiring M]
    (w : ℕ → M) (n : ℕ) :
    ∑ L ∈ NSym.compsOfWeight n, (L.map fun k : ℕ+ ↦ w k.val).prod * (NSym.betaCount L : M) =
      ∑ σ : Equiv.Perm (Fin n), ((maxIncreasingRunLengths σ).map w).prod := by
  symm; rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun σ : Equiv.Perm (Fin n) ↦ NSym.permRunComp σ) (t := NSym.compsOfWeight n)
    (fun σ _ ↦ NSym.mem_compsOfWeight_iff.mpr (NSym.compWeight_permRunComp σ))]
  refine Finset.sum_congr rfl fun L hL ↦ ?_
  have hwL : NSym.compWeight L = n := NSym.mem_compsOfWeight_iff.mp hL; subst hwL
  have hcongr : ∀ σ ∈ Finset.univ.filter
        (fun σ : Equiv.Perm (Fin (NSym.compWeight L)) ↦ NSym.permRunComp σ = L),
      ((maxIncreasingRunLengths σ).map w).prod = (L.map fun k : ℕ+ ↦ w k.val).prod :=
    fun σ hσ ↦ by
      rw [maxIncreasingRunLengths_def, (Finset.mem_filter.mp hσ).2, List.map_map,
        Function.comp_def]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_comm, ← NSym.betaCount_def]
private lemma factorial_mul_coeff_invOfUnit_thinnedExp_eq_runWeight (F : Type*) [CommRing F]
    [Algebra ℚ F] {b r : ℕ} (hb : 1 ≤ b) (hr : 2 ≤ r) {A B : Set ℕ}
    (hA : A ⊆ stretchedOddSet b r) (hB : B ⊆ stretchedEvenSet b r)
    (hbA : b ∈ A) (hOE : IsStretchedOddEnded b r A B) (n : ℕ) :
    (n.factorial : F) *
        PowerSeries.coeff n (PowerSeries.invOfUnit (PowerSeries.thinnedExp F A B) 1) =
      ((∑ L ∈ NSym.compsOfWeight n,
          (L.map fun k : ℕ+ ↦ runWeightStretched b r A B k.val).prod *
            NSym.betaCount L : ℕ) : F) := by
  let a : ℕ → F := fun k ↦ PowerSeries.coeff k (thinnedOgf F A B)
  have ha0 : a 0 = 1 := by simp [a]
  rw [← egf_coeff_thinnedOgf_eq_thinnedExp F A B, cor_run_theorem_ring ha0,
    PowerSeries.coeff_egf, show PowerSeries.mk a = thinnedOgf F A B by ext k; simp [a]]
  have hfac : (n.factorial : F) * algebraMap ℚ F (1 / n.factorial) = 1 := by
    rw [← map_natCast (algebraMap ℚ F) n.factorial, ← map_mul,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one]
  rw [← mul_assoc, hfac, one_mul, Nat.cast_sum]; refine Finset.sum_congr rfl fun L _ ↦ ?_
  rw [Nat.cast_mul]; congr 1
  simp_rw [coeff_invOfUnit_thinnedOgf_eq_runWeight F hb hr hA hB hbA hOE]
  simp [Nat.cast_list_prod, List.map_map, Function.comp_def]
/-- Algebraic Run-Theorem proof of stretched odd-ended reciprocal nonnegativity and permutation
run-weight expansion for `1 ≤ b`, `2 ≤ r`, `A ⊆ stretchedOddSet b r`, `B ⊆ stretchedEvenSet b r`,
`b ∈ A`, and `IsStretchedOddEnded b r A B`. -/
theorem thm_odd_endedstretched_via_run_theorem {b r : ℕ} (hb : 1 ≤ b) (hr : 2 ≤ r)
    {A B : Set ℕ} (hA : A ⊆ stretchedOddSet b r) (hB : B ⊆ stretchedEvenSet b r)
    (hbA : b ∈ A) (hOE : IsStretchedOddEnded b r A B) :
    (∀ n : ℕ, (n.factorial : ℚ) *
          PowerSeries.coeff n (PowerSeries.invOfUnit (PowerSeries.thinnedExp ℚ A B) 1) =
        ((∑ L ∈ NSym.compsOfWeight n,
            (L.map fun k : ℕ+ ↦ runWeightStretched b r A B k.val).prod *
              NSym.betaCount L : ℕ) : ℚ) ∧
      (∑ L ∈ NSym.compsOfWeight n,
          (L.map fun k : ℕ+ ↦ runWeightStretched b r A B k.val).prod * NSym.betaCount L) =
        ∑ σ : Equiv.Perm (Fin n),
          ((maxIncreasingRunLengths σ).map (runWeightStretched b r A B)).prod) ∧
    PowerSeries.HasNonnegCoeffs (PowerSeries.invOfUnit (PowerSeries.thinnedExp ℚ A B) 1) := by
  have hformula := factorial_mul_coeff_invOfUnit_thinnedExp_eq_runWeight ℚ hb hr hA hB hbA hOE
  refine ⟨fun n ↦ ⟨hformula n, by
    simpa using (sum_compsOfWeight_betaCount_eq_sum_perm (M := ℕ)
      (runWeightStretched b r A B) n)⟩, ?_⟩
  rw [PowerSeries.hasNonnegCoeffs_iff]; intro n
  exact (mul_nonneg_iff_of_pos_left (Nat.cast_pos.mpr (Nat.factorial_pos n))).mp
    (by rw [hformula n]; exact Nat.cast_nonneg _)
/-- Algebraic Run-Theorem proof of `r = 2` odd-ended reciprocal nonnegativity and permutation
run-weight expansion (`b = 1, r = 2` specialization). -/
theorem thm_odd_ended_via_run_theorem {A B : Set ℕ} (hA : A ⊆ oddPosSet)
    (hB : B ⊆ evenPosSet) (h1A : 1 ∈ A) (hOE : IsOddEnded A B) :
    (∀ n : ℕ, (n.factorial : ℚ) *
          PowerSeries.coeff n (PowerSeries.invOfUnit (PowerSeries.thinnedExp ℚ A B) 1) =
        ((∑ σ : Equiv.Perm (Fin n),
            ((maxIncreasingRunLengths σ).map (runWeightStretched 1 2 A B)).prod : ℕ) : ℚ)) ∧
    PowerSeries.HasNonnegCoeffs (PowerSeries.invOfUnit (PowerSeries.thinnedExp ℚ A B) 1) := by
  obtain ⟨h, hnn⟩ := thm_odd_endedstretched_via_run_theorem le_rfl le_rfl
    (by rwa [stretchedOddSet_one_two]) (by rwa [stretchedEvenSet_one_two]) h1A
    ((isStretchedOddEnded_one_two_iff_of_subset hA hB).mpr hOE)
  exact ⟨fun n ↦ (h n).1.trans (congrArg Nat.cast (h n).2), hnn⟩
end StretchedRunTheoremProof

/-! ### Theorem 1.1 and the `{1, 5, 6, 7}` Non-`0`/`1` OGF Witness -/
section GesselAndWitness
/-- Odd-index set `{(k * r + 1) * b | k < m}` of subtracted exponents `(kr + 1)b` in Gessel's
thinned exponential polynomial. -/
def gesselOddSet (m b r : ℕ) : Set ℕ := {x : ℕ | ∃ k < m, x = (k * r + 1) * b}
theorem gesselOddSet_def (m b r : ℕ) :
    gesselOddSet m b r = {x : ℕ | ∃ k < m, x = (k * r + 1) * b} := by rfl
@[simp, grind =] theorem mem_gesselOddSet_iff {m b r x : ℕ} :
    x ∈ gesselOddSet m b r ↔ ∃ k < m, x = (k * r + 1) * b := by rfl
/-- Even-index set `{k * r * b | 1 ≤ k < m}` of added exponents `krb` in Gessel's thinned
exponential polynomial. -/
def gesselEvenSet (m b r : ℕ) : Set ℕ := {x : ℕ | ∃ k, 1 ≤ k ∧ k < m ∧ x = k * r * b}
theorem gesselEvenSet_def (m b r : ℕ) :
    gesselEvenSet m b r = {x : ℕ | ∃ k, 1 ≤ k ∧ k < m ∧ x = k * r * b} := by rfl
@[simp, grind =] theorem mem_gesselEvenSet_iff {m b r x : ℕ} :
    x ∈ gesselEvenSet m b r ↔ ∃ k, 1 ≤ k ∧ k < m ∧ x = k * r * b := by rfl
private lemma sum_range_ite_inj {α : Type*} [AddCommMonoid α] {m : ℕ} {g : ℕ → ℕ}
    (hg : Function.Injective g) (n : ℕ) [Decidable (∃ k < m, n = g k)] (v : α) :
    (∑ k ∈ Finset.range m, if n = g k then v else 0) = if ∃ k < m, n = g k then v else 0 := by
  by_cases h : ∃ k < m, n = g k
  · rcases h with ⟨k₀, hk₀, rfl⟩; rw [ite_eq_left ⟨k₀, hk₀, rfl⟩, Finset.sum_eq_single k₀]
    · simp
    · exact fun k _ hne ↦ ite_eq_right fun hEq ↦ hne (hg hEq.symm)
    · exact fun hk ↦ absurd (Finset.mem_range.mpr hk₀) hk
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun k hk ↦ ite_eq_right fun hEq ↦ h ⟨k, Finset.mem_range.mp hk, hEq⟩
/-- Identification of `PowerSeries.thinnedExp F (gesselOddSet m b r) (gesselEvenSet m b r)` with
`∑_{k=0}^{m-1} (X^{krb}/(krb)! - X^{(kr+1)b}/((kr+1)b)!)`. -/
theorem thinnedExp_gessel_eq_sum (F : Type*) [CommRing F] [Algebra ℚ F] {m b r : ℕ}
    (hm : 1 ≤ m) (hb : 1 ≤ b) (hr : 2 ≤ r) :
    PowerSeries.thinnedExp F (gesselOddSet m b r) (gesselEvenSet m b r) =
      ∑ k ∈ Finset.range m,
        (PowerSeries.C (algebraMap ℚ F (1 / (k * r * b).factorial)) *
            PowerSeries.X ^ (k * r * b) -
          PowerSeries.C (algebraMap ℚ F (1 / ((k * r + 1) * b).factorial)) *
            PowerSeries.X ^ ((k * r + 1) * b)) := by
  classical
  have hA : gesselOddSet m b r ⊆ stretchedOddSet b r := fun _ ⟨k, _, hx⟩ ↦ ⟨k, hx⟩
  have hB : gesselEvenSet m b r ⊆ stretchedEvenSet b r := fun _ ⟨k, hk1, _, hx⟩ ↦ ⟨k, hk1, hx⟩
  have hdisj := (disjoint_stretchedOddSet_stretchedEvenSet hb hr).mono hA hB
  have hinjE : Function.Injective (fun k : ℕ ↦ k * r * b) := fun _ _ h ↦
    Nat.eq_of_mul_eq_mul_right (by omega : 0 < r) (Nat.eq_of_mul_eq_mul_right hb h)
  have hinjO : Function.Injective (fun k : ℕ ↦ (k * r + 1) * b) := fun _ _ h ↦ by
    have := Nat.eq_of_mul_eq_mul_right hb h
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < r) (by omega)
  ext n; rw [map_sum]
  have hterm (k : ℕ) : PowerSeries.coeff n
      (PowerSeries.C (algebraMap ℚ F (1 / (k * r * b).factorial)) * PowerSeries.X ^ (k * r * b) -
        PowerSeries.C (algebraMap ℚ F (1 / ((k * r + 1) * b).factorial)) *
          PowerSeries.X ^ ((k * r + 1) * b)) =
      (if n = k * r * b then algebraMap ℚ F (1 / n.factorial) else 0) -
        (if n = (k * r + 1) * b then algebraMap ℚ F (1 / n.factorial) else 0) := by
    rw [map_sub, PowerSeries.coeff_C_mul_X_pow, PowerSeries.coeff_C_mul_X_pow]
    congr 1 <;> split_ifs with h <;> simp [h]
  simp_rw [hterm, Finset.sum_sub_distrib, sum_range_ite_inj hinjE, sum_range_ite_inj hinjO,
    ← mem_gesselOddSet_iff]
  rcases eq_or_ne n 0 with rfl | hn0
  · have h0O : 0 ∉ gesselOddSet m b r := fun ⟨_, _, h⟩ ↦ (Nat.mul_pos (by omega) hb).ne h
    rw [PowerSeries.coeff_thinnedExp_zero, ite_eq_left ⟨0, hm, by simp⟩, ite_eq_right h0O]; simp
  · have hEB : (∃ k < m, n = k * r * b) ↔ n ∈ gesselEvenSet m b r :=
      ⟨fun ⟨k, hk, hEq⟩ ↦ ⟨k, Nat.pos_of_ne_zero fun h0 ↦ hn0 (by simpa [h0] using hEq),
        hk, hEq⟩, fun ⟨k, _, hk, hEq⟩ ↦ ⟨k, hk, hEq⟩⟩
    rw [PowerSeries.coeff_thinnedExp_of_disjoint F hdisj (Nat.pos_of_ne_zero hn0)]
    simp only [hEB]; by_cases hnA : n ∈ gesselOddSet m b r
    · simp [hnA, Set.disjoint_left.mp hdisj hnA]
    · by_cases hnB : n ∈ gesselEvenSet m b r <;> simp [hnA, hnB]
private lemma isStretchedOddEnded_gessel {m b r : ℕ} (hb : 1 ≤ b) (hr : 2 ≤ r) :
    IsStretchedOddEnded b r (gesselOddSet m b r) (gesselEvenSet m b r) := by
  have hA : gesselOddSet m b r ⊆ stretchedOddSet b r := fun _ ⟨k, _, hx⟩ ↦ ⟨k, hx⟩
  have hB : gesselEvenSet m b r ⊆ stretchedEvenSet b r := fun _ ⟨k, hk1, _, hx⟩ ↦ ⟨k, hk1, hx⟩
  rw [isStretchedOddEnded_iff_even_pred_succ hb hr hA hB]
  rintro _ ⟨k, hk1, hkm, rfl⟩; refine ⟨⟨k - 1, by omega, ?_⟩, ⟨k, hkm, by ring⟩⟩
  rw [← Nat.sub_mul, show k * r - (r - 1) = (k - 1) * r + 1 by
    have : (k - 1) * r + r = k * r := by rw [← add_one_mul, Nat.sub_add_cancel hk1]
    omega]
private lemma runTheoremSetS_gessel {m b r : ℕ} (hm : 1 ≤ m) (hb : 1 ≤ b) (hr : 2 ≤ r) :
    runTheoremSetS b r (gesselOddSet m b r) (gesselEvenSet m b r) = {m * r * b} := by
  have hA : gesselOddSet m b r ⊆ stretchedOddSet b r := fun _ ⟨k, _, hx⟩ ↦ ⟨k, hx⟩
  have hB : gesselEvenSet m b r ⊆ stretchedEvenSet b r := fun _ ⟨k, hk1, _, hx⟩ ↦ ⟨k, hk1, hx⟩
  have hOE := isStretchedOddEnded_gessel (m := m) hb hr
  have hdisj := disjoint_stretchedOddSet_stretchedEvenSet hb hr
  have hkr (k : ℕ) : (k * r + 1) * b + (r - 1) * b = (k + 1) * r * b := by
    rw [← add_mul, add_assoc, show 1 + (r - 1) = r by omega, ← add_one_mul]
  ext s; simp only [Set.mem_singleton_iff, mem_runTheoremSetS_iff]; refine ⟨?_, ?_⟩
  · rintro (⟨x, hxTop, rfl⟩ | ⟨x, _, hxBot, hxb, _, rfl⟩)
    · rcases mem_gesselOddSet_iff.mp (isStretchedTop_mem_left hb hr hB hOE hxTop) with
        ⟨k, hkm, rfl⟩
      rw [hkr k]; by_cases hk1m : k + 1 < m
      · rcases isStretchedTop_iff_union.mp hxTop with ⟨_, ⟨_, hnot⟩ | ⟨hxE, _⟩⟩
        · exact absurd (Or.inr ⟨k + 1, by omega, hk1m, hkr k⟩) hnot
        · exact absurd hxE (Set.disjoint_left.mp hdisj ⟨k, rfl⟩)
      · rw [show k + 1 = m by omega]
    · rcases mem_gesselOddSet_iff.mp (isStretchedBottom_mem_left hb hr hB hOE hxBot) with
        ⟨k, hkm, rfl⟩
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ hxb (by simp [hk0])
      rcases isStretchedBottom_iff_union.mp hxBot with ⟨_, ⟨_, hbot⟩ | ⟨hxE, _⟩⟩
      · exact absurd (Or.inr ⟨k, hk1, hkm, by rw [add_mul, one_mul, Nat.add_sub_cancel]⟩)
          (hbot.resolve_left hxb)
      · exact absurd hxE (Set.disjoint_left.mp hdisj ⟨k, rfl⟩)
  · rintro rfl; have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
    refine Or.inl ⟨((m - 1) * r + 1) * b,
      isStretchedTop_iff_union.mpr ⟨Or.inl ⟨m - 1, by omega, rfl⟩, Or.inl ⟨⟨m - 1, rfl⟩, ?_⟩⟩,
      by rw [hkr (m - 1), hm1]⟩
    rw [hkr (m - 1), hm1]; rintro (hmA | ⟨k, _, hkm, hEq⟩)
    · exact Set.disjoint_left.mp hdisj (hA hmA) ⟨m, hm, rfl⟩
    · have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < r) (Nat.eq_of_mul_eq_mul_right hb hEq)
      omega
private lemma filter_compsOfWeight_singleton {M : ℕ} (hM : 1 ≤ M) (t : ℕ) :
    ((NSym.compsOfWeight t).filter fun L ↦ ∀ k ∈ L, k.val = M).card =
      if t % M = 0 then 1 else 0 := by
  let pM : ℕ+ := Nat.toPNat M hM; have hpM : pM.val = M := by simp [pM, Nat.toPNat]
  have hrep_of {L : List ℕ+} (hall : ∀ k ∈ L, k.val = M) : L = List.replicate L.length pM :=
    List.eq_replicate_iff.mpr ⟨rfl, fun k hk ↦ PNat.eq ((hall k hk).trans hpM.symm)⟩
  by_cases hmod : t % M = 0
  · rw [ite_eq_left hmod]
    have hset : ((NSym.compsOfWeight t).filter fun L ↦ ∀ k ∈ L, k.val = M) =
        {List.replicate (t / M) pM} := by
      ext L; simp only [Finset.mem_filter, NSym.mem_compsOfWeight_iff, Finset.mem_singleton]
      refine ⟨fun ⟨hw, hall⟩ ↦ ?_, fun hEq ↦ ?_⟩
      · have hlen : L.length * M = t := by
          conv_rhs => rw [← hw, hrep_of hall]
          rw [NSym.compWeight_def, List.map_replicate, List.sum_replicate, hpM, smul_eq_mul]
        rw [hrep_of hall, show t / M = L.length by rw [← hlen, Nat.mul_div_cancel _ hM]]
      · subst hEq; refine ⟨?_, fun k hk ↦ by rw [List.eq_of_mem_replicate hk, hpM]⟩
        rw [NSym.compWeight_def, List.map_replicate, List.sum_replicate, hpM, smul_eq_mul]
        have hdiv := Nat.div_add_mod t M; rw [hmod, add_zero, mul_comm] at hdiv; exact hdiv
    rw [hset, Finset.card_singleton]
  · rw [ite_eq_right hmod, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro L hL hall
    have hw := NSym.mem_compsOfWeight_iff.mp hL
    rw [hrep_of hall, NSym.compWeight_def, List.map_replicate, List.sum_replicate, hpM,
      smul_eq_mul] at hw
    exact hmod (by rw [← hw, Nat.mul_mod_left])
private lemma runWeightStretched_gessel {m b r : ℕ} (hm : 1 ≤ m) (hb : 1 ≤ b) (hr : 2 ≤ r)
    {ℓ : ℕ} : runWeightStretched b r (gesselOddSet m b r) (gesselEvenSet m b r) ℓ =
      if ∃ j < r, ℓ % (m * r * b) = j * b then 1 else 0 := by
  classical
  have hA : gesselOddSet m b r ⊆ stretchedOddSet b r := fun _ ⟨k, _, hx⟩ ↦ ⟨k, hx⟩
  have hB : gesselEvenSet m b r ⊆ stretchedEvenSet b r := fun _ ⟨k, hk1, _, hx⟩ ↦ ⟨k, hk1, hx⟩
  let M := m * r * b; have hM : 1 ≤ M := Nat.mul_pos (Nat.mul_pos hm (by omega)) hb
  rw [runWeightStretched_eq_sum_range hb hr hA hB (isStretchedOddEnded_gessel hb hr) ℓ]
  have hiff (j : ℕ) (hjr : j < r) : (j * b ≤ ℓ ∧ (ℓ - j * b) % M = 0) ↔ ℓ % M = j * b := by
    have hjM : j * b < M := by
      simpa only [M, mul_assoc] using
        lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hjr hb) (Nat.le_mul_of_pos_left (r * b) hm)
    refine ⟨fun ⟨_, hmod0⟩ ↦ ?_, fun hmod_eq ↦ ⟨hmod_eq ▸ Nat.mod_le ℓ M, ?_⟩⟩
    · obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod0; rw [mul_comm M q] at hq
      rw [show ℓ = q * M + j * b by omega, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hjM]
    · have hdiv := (Nat.div_add_mod ℓ M).symm; rw [hmod_eq] at hdiv
      rw [show ℓ - j * b = M * (ℓ / M) by omega, Nat.mul_mod_right]
  have hcongr : ∀ j ∈ Finset.range r,
      (if j * b ≤ ℓ then ((NSym.compsOfWeight (ℓ - j * b)).filter fun L ↦
        ∀ k ∈ L, k.val ∈ runTheoremSetS b r (gesselOddSet m b r) (gesselEvenSet m b r)).card
       else 0) = if ℓ % M = j * b then 1 else 0 := fun j hj ↦ by
    by_cases hjℓ : j * b ≤ ℓ
    · have hcard : ((NSym.compsOfWeight (ℓ - j * b)).filter fun L ↦
          ∀ k ∈ L, k.val ∈ runTheoremSetS b r (gesselOddSet m b r) (gesselEvenSet m b r)).card =
          ((NSym.compsOfWeight (ℓ - j * b)).filter fun L ↦ ∀ k ∈ L, k.val = M).card := by
        congr 1; ext L; simp [runTheoremSetS_gessel hm hb hr, M]
      rw [ite_eq_left hjℓ, hcard, filter_compsOfWeight_singleton hM]
      simp only [← hiff j (Finset.mem_range.mp hj), hjℓ, true_and]
    · rw [ite_eq_right hjℓ]
      simp only [← hiff j (Finset.mem_range.mp hj), hjℓ, false_and, ↓reduceIte]
  rw [Finset.sum_congr rfl hcongr,
    sum_range_ite_inj (fun _ _ h ↦ Nat.eq_of_mul_eq_mul_right hb h) (ℓ % M) 1]
/-- Stretched run-theorem permutation identity (thinned-exponential form) over any commutative
`ℚ`-algebra `F`: for `1 ≤ m`, `1 ≤ b`, and `2 ≤ r`, `n! * [x^n] (thinnedExp F (gesselOddSet m b r)
(gesselEvenSet m b r))⁻¹` counts permutations of `[n]` whose maximal increasing runs satisfy
`∃ j < r, ℓ % (m * r * b) = j * b`. -/
theorem thm_Gessel_thinnedExp (F : Type*) [CommRing F] [Algebra ℚ F] {m b r : ℕ}
    (hm : 1 ≤ m) (hb : 1 ≤ b) (hr : 2 ≤ r) (n : ℕ) :
    (n.factorial : F) * PowerSeries.coeff n (PowerSeries.invOfUnit
        (PowerSeries.thinnedExp F (gesselOddSet m b r) (gesselEvenSet m b r)) 1) =
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
          ∀ ℓ ∈ maxIncreasingRunLengths σ, ∃ j < r, ℓ % (m * r * b) = j * b).card : F) := by
  have hA : gesselOddSet m b r ⊆ stretchedOddSet b r := fun _ ⟨k, _, hx⟩ ↦ ⟨k, hx⟩
  have hB : gesselEvenSet m b r ⊆ stretchedEvenSet b r := fun _ ⟨k, hk1, _, hx⟩ ↦ ⟨k, hk1, hx⟩
  rw [factorial_mul_coeff_invOfUnit_thinnedExp_eq_runWeight F hb hr hA hB ⟨0, hm, by simp⟩
    (isStretchedOddEnded_gessel hb hr) n]
  congr 1
  have hperm := sum_compsOfWeight_betaCount_eq_sum_perm (M := ℕ)
    (runWeightStretched b r (gesselOddSet m b r) (gesselEvenSet m b r)) n
  simp only [Nat.cast_id] at hperm; rw [hperm, Finset.card_filter]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  induction maxIncreasingRunLengths σ with
  | nil => simp
  | cons ℓ rest ih =>
    simp only [List.map_cons, List.prod_cons, runWeightStretched_gessel hm hb hr, ih,
      List.mem_cons, forall_eq_or_imp]
    by_cases h1 : ∃ j < r, ℓ % (m * r * b) = j * b <;>
      by_cases h2 : ∀ a ∈ rest, ∃ j < r, a % (m * r * b) = j * b <;> simp [h1, h2]
/-- Stretched run-theorem permutation identity over any characteristic-`0` field `F` for `1 ≤ m`,
`1 ≤ b`, and `2 ≤ r`. -/
theorem thm_Gessel {F : Type*} [Field F] [CharZero F] {m b r : ℕ}
    (hm : 1 ≤ m) (hb : 1 ≤ b) (hr : 2 ≤ r) (n : ℕ) :
    (n.factorial : F) * PowerSeries.coeff n
        (∑ k ∈ Finset.range m,
          (PowerSeries.C (1 / ((k * r * b).factorial : F)) * PowerSeries.X ^ (k * r * b) -
            PowerSeries.C (1 / (((k * r + 1) * b).factorial : F)) *
              PowerSeries.X ^ ((k * r + 1) * b)))⁻¹ =
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
          ∀ ℓ ∈ maxIncreasingRunLengths σ, ∃ j < r, ℓ % (m * r * b) = j * b).card : F) := by
  have hsum_eq : (∑ k ∈ Finset.range m,
      (PowerSeries.C (1 / ((k * r * b).factorial : F)) * PowerSeries.X ^ (k * r * b) -
        PowerSeries.C (1 / (((k * r + 1) * b).factorial : F)) *
          PowerSeries.X ^ ((k * r + 1) * b))) =
      PowerSeries.thinnedExp F (gesselOddSet m b r) (gesselEvenSet m b r) := by
    rw [thinnedExp_gessel_eq_sum F hm hb hr]; exact Finset.sum_congr rfl fun k _ ↦ by simp
  have hc : PowerSeries.constantCoeff
      (PowerSeries.thinnedExp F (gesselOddSet m b r) (gesselEvenSet m b r)) = (1 : Fˣ) := by simp
  rw [hsum_eq, ← PowerSeries.invOfUnit_eq' _ 1 hc, thm_Gessel_thinnedExp F hm hb hr n]
/-- Nonnegativity of `invOfUnit (thinnedExp ℚ (gesselOddSet m b r) (gesselEvenSet m b r)) 1` for
`1 ≤ m`, `1 ≤ b`, and `2 ≤ r`. -/
theorem hasNonnegCoeffs_invOfUnit_thinnedExp_gessel {m b r : ℕ}
    (hm : 1 ≤ m) (hb : 1 ≤ b) (hr : 2 ≤ r) : PowerSeries.HasNonnegCoeffs (PowerSeries.invOfUnit
      (PowerSeries.thinnedExp ℚ (gesselOddSet m b r) (gesselEvenSet m b r)) 1) := by
  rw [PowerSeries.hasNonnegCoeffs_iff]; intro n
  exact (mul_nonneg_iff_of_pos_left (Nat.cast_pos.mpr (Nat.factorial_pos n))).mp
    (by rw [thm_Gessel_thinnedExp ℚ hm hb hr n]; exact Nat.cast_nonneg _)
/-- Odd-endedness of the pair `A = {1, 5, 7}`, `B = {6}` with `1 ∈ A`. -/
theorem isOddEnded_witness_1567 :
    ({1, 5, 7} : Set ℕ) ⊆ oddPosSet ∧ ({6} : Set ℕ) ⊆ evenPosSet ∧
      (1 : ℕ) ∈ ({1, 5, 7} : Set ℕ) ∧ IsOddEnded ({1, 5, 7} : Set ℕ) ({6} : Set ℕ) := by
  have hA : ({1, 5, 7} : Set ℕ) ⊆ oddPosSet := by
    rintro x (rfl | rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨2, rfl⟩; exact ⟨3, rfl⟩]
  have hB : ({6} : Set ℕ) ⊆ evenPosSet := by rintro x rfl; exact ⟨⟨3, rfl⟩, by omega⟩
  exact ⟨hA, hB, by simp, (isOddEnded_iff_even_pred_succ hA hB).mpr (by rintro x rfl; simp)⟩
/-- Non-`0`/`1` ordinary-generating-function witness on `A = {1, 5, 7}`, `B = {6}`:
`[x^5] (1 - x - x^5 + x^6 - x^7)⁻¹ = 2`, while `(thinnedExp ℚ {1, 5, 7} {6})⁻¹` has all
nonnegative coefficients. -/
theorem coeff_five_invOfUnit_thinnedOgf_1567 :
    PowerSeries.coeff 5 (PowerSeries.invOfUnit (thinnedOgf ℚ {1, 5, 7} {6}) 1) = 2 ∧
      PowerSeries.coeff 5 (thinnedOgf ℚ {1, 5, 7} {6})⁻¹ = 2 ∧
      PowerSeries.HasNonnegCoeffs
        (PowerSeries.invOfUnit (PowerSeries.thinnedExp ℚ {1, 5, 7} {6}) 1) := by
  obtain ⟨hA, hB, h1A, hOE⟩ := isOddEnded_witness_1567
  let G : PowerSeries ℚ := thinnedOgf ℚ {1, 5, 7} {6}; let U := PowerSeries.invOfUnit G 1
  have hG : G = 1 - PowerSeries.X - PowerSeries.X ^ 5 + PowerSeries.X ^ 6 -
      PowerSeries.X ^ 7 := by
    ext n; rcases eq_or_ne n 0 with rfl | hn0; · simp [G]
    rw [show G = thinnedOgf ℚ {1, 5, 7} {6} from rfl,
      coeff_thinnedOgf_of_disjoint ℚ (by simp) (Nat.pos_of_ne_zero hn0)]
    simp only [map_sub, map_add, PowerSeries.coeff_one, ite_eq_right hn0,
      PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
    by_cases h1 : n = 1 <;> by_cases h5 : n = 5 <;> by_cases h6 : n = 6 <;>
      by_cases h7 : n = 7 <;> simp_all
  have hG0 : PowerSeries.constantCoeff G = (1 : ℚˣ) := by simp [G]
  let P : PowerSeries ℚ := 1 + PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 3 +
    PowerSeries.X ^ 4 + 2 * PowerSeries.X ^ 5
  let R : PowerSeries ℚ := -2 - PowerSeries.X - PowerSeries.X ^ 2 - PowerSeries.X ^ 3 -
    2 * PowerSeries.X ^ 4 + PowerSeries.X ^ 5 - 2 * PowerSeries.X ^ 6
  have hPG : P * G = 1 + R * PowerSeries.X ^ 6 := by dsimp [P, R]; rw [hG]; ring
  have hPU : P = U + (R * U) * PowerSeries.X ^ 6 := by
    calc P = P * (G * U) := by rw [PowerSeries.mul_invOfUnit G 1 hG0, mul_one]
      _ = (P * G) * U := (mul_assoc P G U).symm
      _ = U + (R * U) * PowerSeries.X ^ 6 := by rw [hPG]; ring
  have hc5 : PowerSeries.coeff 5 U = 2 := by
    have hc : PowerSeries.coeff 5 P =
        PowerSeries.coeff 5 U + PowerSeries.coeff 5 ((R * U) * PowerSeries.X ^ 6) := by
      rw [← map_add, ← hPU]
    rw [coeff_mul_X_pow, ite_eq_right (by decide : ¬ 6 ≤ 5), add_zero] at hc
    exact hc.symm.trans (by dsimp [P]; simp [PowerSeries.coeff_one, PowerSeries.coeff_X,
      PowerSeries.coeff_X_pow])
  exact ⟨hc5, by rwa [← PowerSeries.invOfUnit_eq' G 1 hG0],
    (thm_odd_ended_via_run_theorem hA hB h1A hOE).2⟩
end GesselAndWitness

end Papers.arxiv_2303_14057
