module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Damásdi, Zichao Dong, Manfred
   Scheucher, Ji Zeng, "Saturation results around the Erdős–Szekeres problem", arXiv:2312.01223,
   https://arxiv.org/abs/2312.01223, DOI: https://doi.org/10.1016/j.ejc.2025.104236. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.CupCap.Ramsey

/-!
# Cup–Cap Saturation Definitions, Symmetries, and Very Generic Point Sets

This module defines the shared planar cup-versus-cap Ramsey and saturation quantities from
Section 1.2 and Section 4, together with vertical lines, spanned lines, rays, and very generic
planar point sets from Section 5 of Damásdi, Dong, Scheucher, and Zeng, *Saturation results around
the Erdős–Szekeres problem* (`arXiv:2312.01223`, `main.tex`), all
under standard Lean axioms.

## Main declarations

- **Cup–cap Ramsey and saturation numbers**:
  `Papers.arxiv_2312_01223.IsGenericWithRespectTo`,
  `Papers.arxiv_2312_01223.ramCupCap`,
  `Papers.arxiv_2312_01223.IsCupCapSaturated`,
  `Papers.arxiv_2312_01223.satCupCap`,
  `Papers.arxiv_2312_01223.satCupCap_le_ramCupCap`,
  `Papers.arxiv_2312_01223.satCupCap_comm`.
- **Lines, rays, and very generic point sets**:
  `Papers.arxiv_2312_01223.vertLine`,
  `Papers.arxiv_2312_01223.spannedLine`,
  `Papers.arxiv_2312_01223.planarRay`,
  `Papers.arxiv_2312_01223.spannedLineIntersections`,
  `Papers.arxiv_2312_01223.IsVeryGeneric`,
  `Papers.arxiv_2312_01223.IsVeryGeneric.isPlanarGeneric`.
-/

public section

namespace Papers.arxiv_2312_01223

open EuclideanGeometry Set
open scoped Affine EuclideanSpace

/-! ### Section 1.2: Cup–Cap Ramsey and Saturation Numbers -/

/-- A point `q` is **generic with respect to** `P` (`main.tex:94`) if `P ∪ {q}` is planar generic.
-/
def IsGenericWithRespectTo (P : Set (EuclideanSpace ℝ (Fin 2)))
    (q : EuclideanSpace ℝ (Fin 2)) : Prop :=
  IsPlanarGeneric (insert q P)

theorem isGenericWithRespectTo_def (P : Set (EuclideanSpace ℝ (Fin 2)))
    (q : EuclideanSpace ℝ (Fin 2)) :
    IsGenericWithRespectTo P q = IsPlanarGeneric (insert q P) := by rfl

@[simp, grind =]
theorem isGenericWithRespectTo_iff {P : Set (EuclideanSpace ℝ (Fin 2))}
    {q : EuclideanSpace ℝ (Fin 2)} :
    IsGenericWithRespectTo P q ↔ IsPlanarGeneric (insert q P) := by rfl

/-- The planar cup-versus-cap Ramsey number $\mathrm{ram}_{\mathsf{c}}(k, \ell)$ (`main.tex:96-99`),
defined on the canonical `EuclideanGeometry.planarCupCapRamsey` carrier. -/
noncomputable def ramCupCap (k l : ℕ) : ℕ :=
  planarCupCapRamsey k l

theorem ramCupCap_def (k l : ℕ) : ramCupCap k l = planarCupCapRamsey k l := by rfl

theorem ramCupCap_eq {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) :
    ramCupCap k l = (k + l - 4).choose (k - 2) :=
  planarCupCapRamsey_eq hk hl

@[simp] theorem ramCupCap_zero_left (l : ℕ) : ramCupCap 0 l = 0 :=
  planarCupCapRamsey_zero_left l

@[simp] theorem ramCupCap_zero_right (k : ℕ) : ramCupCap k 0 = 0 :=
  planarCupCapRamsey_zero_right k

@[simp] theorem ramCupCap_one_left (l : ℕ) : ramCupCap 1 l = 0 :=
  planarCupCapRamsey_one_left l

@[simp] theorem ramCupCap_one_right (k : ℕ) : ramCupCap k 1 = 0 :=
  planarCupCapRamsey_one_right k

theorem ramCupCap_comm (k l : ℕ) : ramCupCap k l = ramCupCap l k :=
  planarCupCapRamsey_symm k l

/-- A finite planar point set `P` is **$(k, \ell)$-cup-cap-saturated** (`main.tex:101, 624`) if `P`
is planar generic, $(k, \ell)$-cup-cap-free, and adding any new point `q ∉ P` with `P ∪ {q}` planar
generic creates a $k$-cup or an $\ell$-cap. -/
def IsCupCapSaturated (k l : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  IsPlanarGeneric (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
    IsCupCapFree (P : Set (EuclideanSpace ℝ (Fin 2))) k l ∧
    ∀ q : EuclideanSpace ℝ (Fin 2), q ∉ P →
      IsPlanarGeneric (insert q (P : Set (EuclideanSpace ℝ (Fin 2)))) →
      ¬ IsCupCapFree (insert q (P : Set (EuclideanSpace ℝ (Fin 2)))) k l

theorem isCupCapSaturated_def (k l : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsCupCapSaturated k l P =
      (IsPlanarGeneric (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
        IsCupCapFree (P : Set (EuclideanSpace ℝ (Fin 2))) k l ∧
        ∀ q : EuclideanSpace ℝ (Fin 2), q ∉ P →
          IsPlanarGeneric (insert q (P : Set (EuclideanSpace ℝ (Fin 2)))) →
          ¬ IsCupCapFree (insert q (P : Set (EuclideanSpace ℝ (Fin 2)))) k l) := by rfl

@[grind =]
theorem isCupCapSaturated_iff {k l : ℕ} {P : Finset (EuclideanSpace ℝ (Fin 2))} :
    IsCupCapSaturated k l P ↔
      IsPlanarGeneric (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
        IsCupCapFree (P : Set (EuclideanSpace ℝ (Fin 2))) k l ∧
        ∀ q : EuclideanSpace ℝ (Fin 2), q ∉ P →
          IsPlanarGeneric (insert q (P : Set (EuclideanSpace ℝ (Fin 2)))) →
          ¬ IsCupCapFree (insert q (P : Set (EuclideanSpace ℝ (Fin 2)))) k l := by rfl

theorem IsCupCapSaturated.isPlanarGeneric {k l : ℕ} {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (h : IsCupCapSaturated k l P) : IsPlanarGeneric (P : Set (EuclideanSpace ℝ (Fin 2))) :=
  h.1

theorem IsCupCapSaturated.isCupCapFree {k l : ℕ} {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (h : IsCupCapSaturated k l P) : IsCupCapFree (P : Set (EuclideanSpace ℝ (Fin 2))) k l :=
  h.2.1

theorem IsCupCapSaturated.not_isCupCapFree_insert {k l : ℕ}
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (h : IsCupCapSaturated k l P)
    {q : EuclideanSpace ℝ (Fin 2)} (hqP : q ∉ P)
    (hgen : IsPlanarGeneric (insert q (P : Set (EuclideanSpace ℝ (Fin 2))))) :
    ¬ IsCupCapFree (insert q (P : Set (EuclideanSpace ℝ (Fin 2)))) k l :=
  h.2.2 q hqP hgen

theorem IsCupCapSaturated.hasCup_or_hasCap_insert {k l : ℕ}
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (h : IsCupCapSaturated k l P)
    {q : EuclideanSpace ℝ (Fin 2)} (hqP : q ∉ P)
    (hgen : IsPlanarGeneric (insert q (P : Set (EuclideanSpace ℝ (Fin 2))))) :
    HasCup (insert q (P : Set (EuclideanSpace ℝ (Fin 2)))) k ∨
      HasCap (insert q (P : Set (EuclideanSpace ℝ (Fin 2)))) l := by
  have hnot := h.not_isCupCapFree_insert hqP hgen
  rw [isCupCapFree_iff, not_and_or, not_not, not_not] at hnot
  exact hnot

/-- No set is $(0, \ell)$-cup-cap-saturated since $\varnothing$ is a $0$-cup. -/
theorem not_isCupCapSaturated_zero_left (l : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    ¬ IsCupCapSaturated 0 l P := by
  intro h
  exact h.isCupCapFree.1 ⟨∅, by simp, rfl, isCup_empty⟩

/-- No set is $(k, 0)$-cup-cap-saturated since $\varnothing$ is a $0$-cap. -/
theorem not_isCupCapSaturated_zero_right (k : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    ¬ IsCupCapSaturated k 0 P := by
  intro h
  exact h.isCupCapFree.2 ⟨∅, by simp, rfl, isCap_empty⟩

/-- Any planar generic $(k, \ell)$-cup-cap-free set of maximum cardinality
$\mathrm{ram}_{\mathsf{c}}(k, \ell)$ ($k, \ell \ge 1$) is automatically
$(k, \ell)$-cup-cap-saturated (`main.tex:658`). -/
theorem isCupCapSaturated_of_card_eq_ramCupCap {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgen : IsPlanarGeneric (P : Set (EuclideanSpace ℝ (Fin 2))))
    (hfree : IsCupCapFree (P : Set (EuclideanSpace ℝ (Fin 2))) k l)
    (hcard : P.card = ramCupCap k l) : IsCupCapSaturated k l P := by
  classical
  refine ⟨hgen, hfree, fun q hqP hqgen hqfree ↦ ?_⟩
  have hmem : (insert q P).card ∈
      {n : ℕ | ∃ Q : Finset (EuclideanSpace ℝ (Fin 2)),
        Q.card = n ∧ IsPlanarGeneric (Q : Set (EuclideanSpace ℝ (Fin 2))) ∧
          IsCupCapFree (Q : Set (EuclideanSpace ℝ (Fin 2))) k l} :=
    ⟨insert q P, rfl, by simpa using hqgen, by simpa using hqfree⟩
  have hle : (insert q P).card ≤ ramCupCap k l :=
    le_csSup (planarCupCapRamsey_set_bddAbove hk hl) hmem
  rw [Finset.card_insert_of_notMem hqP, hcard] at hle
  omega

/-- Existence of a $(k, \ell)$-cup-cap-saturated set of cardinality
$\mathrm{ram}_{\mathsf{c}}(k, \ell)$ for all $k, \ell \ge 1$. -/
theorem exists_isCupCapSaturated_card_eq_ramCupCap {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
      P.card = ramCupCap k l ∧ IsCupCapSaturated k l P := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · refine ⟨∅, by simp, by simp,
      ⟨fun ⟨C, hC, hcard, _⟩ ↦ by
        have hsub : C = ∅ := Finset.subset_empty.mp (Finset.coe_subset.mp hC)
        subst hsub; simp at hcard,
       fun ⟨C, hC, hcard, _⟩ ↦ by
        have hsub : C = ∅ := Finset.subset_empty.mp (Finset.coe_subset.mp hC)
        subst hsub; simp at hcard; omega⟩,
      fun q _ _ hfree ↦ hfree.1 ⟨{q}, by simp, by simp, isCup_singleton q⟩⟩
  · rcases eq_or_lt_of_le hl with rfl | hl2
    · refine ⟨∅, by simp, by simp,
        ⟨fun ⟨C, hC, hcard, _⟩ ↦ by
          have hsub : C = ∅ := Finset.subset_empty.mp (Finset.coe_subset.mp hC)
          subst hsub; simp at hcard; omega,
         fun ⟨C, hC, hcard, _⟩ ↦ by
          have hsub : C = ∅ := Finset.subset_empty.mp (Finset.coe_subset.mp hC)
          subst hsub; simp at hcard⟩,
        fun q _ _ hfree ↦ hfree.2 ⟨{q}, by simp, by simp, isCap_singleton q⟩⟩
    · obtain ⟨P, hgen, hfree, hcard⟩ :=
        exists_isCupCapFree_card_eq (k + l) k l (Nat.succ_le_of_lt hk2)
          (Nat.succ_le_of_lt hl2) rfl
      have hram : P.card = ramCupCap k l := by
        rw [hcard, ramCupCap_eq (Nat.succ_le_of_lt hk2) (Nat.succ_le_of_lt hl2)]
      exact ⟨P, hram, isCupCapSaturated_of_card_eq_ramCupCap hk hl hgen hfree hram⟩

private lemma isCupCapFree_image_of_eqv {f g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hgf : ∀ p, g (f p) = p) (hfg : ∀ p, f (g p) = p)
    (hcup : ∀ [DecidableEq (EuclideanSpace ℝ (Fin 2))] (C : Finset (EuclideanSpace ℝ (Fin 2))),
      IsCup (C.image f) ↔ IsCup C)
    (hcap : ∀ [DecidableEq (EuclideanSpace ℝ (Fin 2))] (C : Finset (EuclideanSpace ℝ (Fin 2))),
      IsCap (C.image f) ↔ IsCap C)
    (S : Set (EuclideanSpace ℝ (Fin 2))) (k l : ℕ) :
    IsCupCapFree (f '' S) k l ↔ IsCupCapFree S k l := by
  classical
  have finj : Function.Injective f := Function.LeftInverse.injective hgf
  have ginj : Function.Injective g := Function.LeftInverse.injective hfg
  have hcup_S : HasCup (f '' S) k ↔ HasCup S k := by
    constructor
    · rintro ⟨C, hCS, hcard, hc⟩
      refine ⟨C.image g, ?_, ?_, ?_⟩
      · intro x hx; rw [Finset.coe_image] at hx; rcases hx with ⟨y, hy, rfl⟩
        rcases hCS hy with ⟨z, hz, rfl⟩; rwa [hgf]
      · rw [Finset.card_image_of_injective _ ginj, hcard]
      · rw [← hcup (C.image g)]
        have himg : (C.image g).image f = C := by
          ext x; simp only [Finset.mem_image]
          refine ⟨fun ⟨_, ⟨z, hz, rfl⟩, hx⟩ ↦ by rw [← hx, hfg]; exact hz,
            fun hx ↦ ⟨g x, ⟨x, hx, rfl⟩, hfg x⟩⟩
        rwa [himg]
    · rintro ⟨C, hCS, hcard, hc⟩
      refine ⟨C.image f, ?_, ?_, (hcup C).mpr hc⟩
      · intro x hx; rw [Finset.coe_image] at hx; rcases hx with ⟨y, hy, rfl⟩
        exact Set.mem_image_of_mem f (hCS hy)
      · rw [Finset.card_image_of_injective _ finj, hcard]
  have hcap_S : HasCap (f '' S) l ↔ HasCap S l := by
    constructor
    · rintro ⟨C, hCS, hcard, hc⟩
      refine ⟨C.image g, ?_, ?_, ?_⟩
      · intro x hx; rw [Finset.coe_image] at hx; rcases hx with ⟨y, hy, rfl⟩
        rcases hCS hy with ⟨z, hz, rfl⟩; rwa [hgf]
      · rw [Finset.card_image_of_injective _ ginj, hcard]
      · rw [← hcap (C.image g)]
        have himg : (C.image g).image f = C := by
          ext x; simp only [Finset.mem_image]
          refine ⟨fun ⟨_, ⟨z, hz, rfl⟩, hx⟩ ↦ by rw [← hx, hfg]; exact hz,
            fun hx ↦ ⟨g x, ⟨x, hx, rfl⟩, hfg x⟩⟩
        rwa [himg]
    · rintro ⟨C, hCS, hcard, hc⟩
      refine ⟨C.image f, ?_, ?_, (hcap C).mpr hc⟩
      · intro x hx; rw [Finset.coe_image] at hx; rcases hx with ⟨y, hy, rfl⟩
        exact Set.mem_image_of_mem f (hCS hy)
      · rw [Finset.card_image_of_injective _ finj, hcard]
  simp only [isCupCapFree_iff, hcup_S, hcap_S]

private lemma isCupCapSaturated_image_of_eqv [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    {k₁ l₁ k₂ l₂ : ℕ} {f g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hgf : ∀ p, g (f p) = p) (hfg : ∀ p, f (g p) = p)
    (hgen_f : ∀ S, IsPlanarGeneric (f '' S) ↔ IsPlanarGeneric S)
    (hfree_f : ∀ S, IsCupCapFree (f '' S) k₁ l₁ ↔ IsCupCapFree S k₂ l₂)
    (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsCupCapSaturated k₁ l₁ (P.image f) ↔ IsCupCapSaturated k₂ l₂ P := by
  have finj : Function.Injective f := Function.LeftInverse.injective hgf
  rw [isCupCapSaturated_iff, isCupCapSaturated_iff, Finset.coe_image, hgen_f, hfree_f]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h q hqP hqg ↦ ?_, fun h q hqP hqg ↦ ?_⟩
  · have hqf : f q ∉ P.image f := by
      simp only [Finset.mem_image, finj.eq_iff, exists_eq_right]; exact hqP
    have himg : f '' insert q (P : Set (EuclideanSpace ℝ (Fin 2))) =
        insert (f q) (f '' (P : Set (EuclideanSpace ℝ (Fin 2)))) := Set.image_insert_eq
    rw [← hfree_f, himg]
    exact h (f q) hqf (by rw [← himg, hgen_f]; exact hqg)
  · have hqgP : g q ∉ P := fun hmem ↦ hqP (by
      rw [← hfg q]; exact Finset.mem_image_of_mem f hmem)
    have himg : f '' insert (g q) (P : Set (EuclideanSpace ℝ (Fin 2))) =
        insert q (f '' (P : Set (EuclideanSpace ℝ (Fin 2)))) := by
      rw [Set.image_insert_eq, hfg]
    rw [← himg, hfree_f]
    exact h (g q) hqgP (by rw [← hgen_f, himg]; exact hqg)

theorem isCupCapSaturated_image_add_right_iff [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    {k l : ℕ} (P : Finset (EuclideanSpace ℝ (Fin 2))) (t : EuclideanSpace ℝ (Fin 2)) :
    IsCupCapSaturated k l (P.image (· + t)) ↔ IsCupCapSaturated k l P :=
  isCupCapSaturated_image_of_eqv (fun p ↦ add_neg_cancel_right p t)
    (fun p ↦ neg_add_cancel_right p t) (fun S ↦ isPlanarGeneric_image_add_right S t)
    (fun S ↦ isCupCapFree_image_of_eqv (fun p ↦ add_neg_cancel_right p t)
      (fun p ↦ neg_add_cancel_right p t) (fun C ↦ isCup_image_add_right_iff C t)
      (fun C ↦ isCap_image_add_right_iff C t) S k l) P

@[simp]
theorem isCupCapSaturated_image_planarAnisoScale_iff [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    {k l : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsCupCapSaturated k l (P.image (planarAnisoScale α β)) ↔ IsCupCapSaturated k l P := by
  have hinv1 : ∀ p, planarAnisoScale α⁻¹ β⁻¹ (planarAnisoScale α β p) = p :=
    fun p ↦ ext_fin_two.mpr ⟨by simp [inv_mul_cancel_left₀ hα.ne'],
      by simp [inv_mul_cancel_left₀ hβ.ne']⟩
  have hinv2 : ∀ p, planarAnisoScale α β (planarAnisoScale α⁻¹ β⁻¹ p) = p :=
    fun p ↦ ext_fin_two.mpr ⟨by simp [mul_inv_cancel_left₀ hα.ne'],
      by simp [mul_inv_cancel_left₀ hβ.ne']⟩
  exact isCupCapSaturated_image_of_eqv hinv1 hinv2
    (isPlanarGeneric_image_planarAnisoScale hα hβ)
    (fun S ↦ isCupCapFree_image_of_eqv hinv1 hinv2
      (fun C ↦ isCup_image_planarAnisoScale_iff hα hβ C)
      (fun C ↦ isCap_image_planarAnisoScale_iff hα hβ C) S k l) P

@[simp]
theorem isCupCapSaturated_image_planarVertShear_iff [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    {k l : ℕ} (m : ℝ) (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsCupCapSaturated k l (P.image (planarVertShear m)) ↔ IsCupCapSaturated k l P := by
  have hinv1 : ∀ p, planarVertShear (-m) (planarVertShear m p) = p :=
    fun p ↦ ext_fin_two.mpr ⟨by simp, by simp⟩
  have hinv2 : ∀ p, planarVertShear m (planarVertShear (-m) p) = p :=
    fun p ↦ ext_fin_two.mpr ⟨by simp, by simp⟩
  exact isCupCapSaturated_image_of_eqv hinv1 hinv2
    (isPlanarGeneric_image_planarVertShear m)
    (fun S ↦ isCupCapFree_image_of_eqv hinv1 hinv2
      (fun C ↦ isCup_image_planarVertShear_iff m C)
      (fun C ↦ isCap_image_planarVertShear_iff m C) S k l) P

@[simp]
theorem isCupCapSaturated_image_planarReflectY_iff [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    {k l : ℕ} (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsCupCapSaturated k l (P.image planarReflectY) ↔ IsCupCapSaturated l k P :=
  isCupCapSaturated_image_of_eqv planarReflectY_involutive planarReflectY_involutive
    isPlanarGeneric_image_planarReflectY
    (fun S ↦ isCupCapFree_image_planarReflectY_iff S k l) P

/-- The planar cup-versus-cap saturation number $\mathrm{sat}_{\mathsf{c}}(k, \ell)$
(`main.tex:101`), defined as the minimum cardinality of a $(k, \ell)$-cup-cap-saturated finite
planar point set (totalized to `0` when $k = 0$ or $\ell = 0$). -/
noncomputable def satCupCap (k l : ℕ) : ℕ :=
  sInf {n : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)), P.card = n ∧ IsCupCapSaturated k l P}

theorem satCupCap_def (k l : ℕ) :
    satCupCap k l = sInf {n : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
      P.card = n ∧ IsCupCapSaturated k l P} := by rfl

@[simp] theorem satCupCap_zero_left (l : ℕ) : satCupCap 0 l = 0 := by
  have hemp : {n : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
      P.card = n ∧ IsCupCapSaturated 0 l P} = ∅ := by
    ext n
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
    intro P _ hsat
    exact not_isCupCapSaturated_zero_left l P hsat
  rw [satCupCap_def, hemp]
  simp

@[simp] theorem satCupCap_zero_right (k : ℕ) : satCupCap k 0 = 0 := by
  have hemp : {n : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
      P.card = n ∧ IsCupCapSaturated k 0 P} = ∅ := by
    ext n
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
    intro P _ hsat
    exact not_isCupCapSaturated_zero_right k P hsat
  rw [satCupCap_def, hemp]
  simp

/-- Nonemptiness of the defining set of `satCupCap k l` for all $k, \ell \ge 1$. -/
theorem nonempty_setOf_isCupCapSaturated {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    {n : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
      P.card = n ∧ IsCupCapSaturated k l P}.Nonempty := by
  obtain ⟨P, hcard, hsat⟩ := exists_isCupCapSaturated_card_eq_ramCupCap hk hl
  exact ⟨ramCupCap k l, P, hcard, hsat⟩

/-- Attainment of `satCupCap k l` by a $(k, \ell)$-cup-cap-saturated set for all $k, \ell \ge 1$.
-/
theorem exists_isCupCapSaturated_card_eq_satCupCap {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
      P.card = satCupCap k l ∧ IsCupCapSaturated k l P :=
  Nat.sInf_mem (nonempty_setOf_isCupCapSaturated hk hl)

/-- Every $(k, \ell)$-cup-cap-saturated set has cardinality at least `satCupCap k l`. -/
theorem IsCupCapSaturated.satCupCap_le_card {k l : ℕ} {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (h : IsCupCapSaturated k l P) : satCupCap k l ≤ P.card :=
  Nat.sInf_le ⟨P, rfl, h⟩

/-- For all $k, \ell \in \mathbb{N}$,
$\mathrm{sat}_{\mathsf{c}}(k, \ell) \le \mathrm{ram}_{\mathsf{c}}(k, \ell)$ (`main.tex:499`). -/
theorem satCupCap_le_ramCupCap (k l : ℕ) : satCupCap k l ≤ ramCupCap k l := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rcases Nat.eq_zero_or_pos l with rfl | hl
    · simp
    · obtain ⟨P, hcard, hsat⟩ := exists_isCupCapSaturated_card_eq_ramCupCap hk hl
      exact hcard ▸ hsat.satCupCap_le_card

/-- Horizontal reflection symmetry
$\mathrm{sat}_{\mathsf{c}}(k, \ell) = \mathrm{sat}_{\mathsf{c}}(\ell, k)$ (`main.tex:499`). -/
theorem satCupCap_comm (k l : ℕ) : satCupCap k l = satCupCap l k := by
  classical
  have heq : {n : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
      P.card = n ∧ IsCupCapSaturated k l P} =
      {n : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
        P.card = n ∧ IsCupCapSaturated l k P} := by
    ext n
    simp only [mem_ofPred_eq]
    refine ⟨fun ⟨P, hcard, hsat⟩ ↦ ⟨P.image planarReflectY, ?_, ?_⟩,
      fun ⟨P, hcard, hsat⟩ ↦ ⟨P.image planarReflectY, ?_, ?_⟩⟩
    · rwa [Finset.card_image_of_injective _ planarReflectY_injective]
    · rwa [isCupCapSaturated_image_planarReflectY_iff]
    · rwa [Finset.card_image_of_injective _ planarReflectY_injective]
    · rwa [isCupCapSaturated_image_planarReflectY_iff]
  rw [satCupCap_def, satCupCap_def, heq]

/-! ### Section 5 Preparation: Vertical Lines, Spanned Lines, Rays, and Very Generic Sets -/

/-- The vertical affine line $\mathsf{line}(p) = \{z \in \mathbb{R}^2 : x(z) = x(p)\}$ through `p`
(`main.tex:664`). -/
noncomputable def vertLine (p : EuclideanSpace ℝ (Fin 2)) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
  line[ℝ, p, planarPoint (p 0) (p 1 + 1)]

theorem vertLine_def (p : EuclideanSpace ℝ (Fin 2)) :
    vertLine p = line[ℝ, p, planarPoint (p 0) (p 1 + 1)] := by rfl

@[simp]
theorem mem_vertLine_iff {p z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ vertLine p ↔ z 0 = p 0 := by
  rw [vertLine_def, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨r, rfl⟩
    simp [AffineMap.lineMap_apply]
  · intro hz
    refine ⟨z 1 - p 1, ext_fin_two.mpr ⟨?_, ?_⟩⟩
    · simp [AffineMap.lineMap_apply, hz]
    · simp [AffineMap.lineMap_apply]

/-- The affine line $\mathsf{line}(p, q)$ spanned by `p` and `q` (`main.tex:665`), represented on
Mathlib's canonical `line[ℝ, p, q]` (`affineSpan ℝ {p, q}`). -/
noncomputable abbrev spannedLine (p q : EuclideanSpace ℝ (Fin 2)) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
  line[ℝ, p, q]

/-- Slope equation for membership in `spannedLine p q` when `p 0 ≠ q 0`. -/
theorem mem_spannedLine_iff_of_ne {p q z : EuclideanSpace ℝ (Fin 2)} (hpq : p 0 ≠ q 0) :
    z ∈ spannedLine p q ↔ z 1 = p 1 + planarSlope p q * (z 0 - p 0) := by
  have hsub : q 0 - p 0 ≠ 0 := sub_ne_zero.mpr hpq.symm
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨r, rfl⟩
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, planarSlope_def]
    field_simp [hsub]
    ring
  · intro hz
    refine ⟨(z 0 - p 0) / (q 0 - p 0), ext_fin_two.mpr ⟨?_, ?_⟩⟩
    · simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
        PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp [hsub]
      ring
    · simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
        PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      rw [hz, planarSlope_def]
      field_simp [hsub]
      ring

/-- Closed ray $\mathsf{ray}(p, q) = \{p + t(q - p) : t \ge 0\}$ emanating from `p` through `q`
(`main.tex:666`). -/
def planarRay (p q : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | ∃ t : ℝ, 0 ≤ t ∧ z = p + t • (q - p)}

theorem planarRay_def (p q : EuclideanSpace ℝ (Fin 2)) :
    planarRay p q = {z | ∃ t : ℝ, 0 ≤ t ∧ z = p + t • (q - p)} := by rfl

@[simp, grind =]
theorem mem_planarRay_iff {p q z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ planarRay p q ↔ ∃ t : ℝ, 0 ≤ t ∧ z = p + t • (q - p) := by rfl

/-- The set $Q_0$ of intersection points of distinct lines spanned by pairs of points in `S`
(`main.tex:646, 677`). -/
def spannedLineIntersections (S : Set (EuclideanSpace ℝ (Fin 2))) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | ∃ p₁ ∈ S, ∃ p₂ ∈ S, ∃ p₃ ∈ S, ∃ p₄ ∈ S,
    p₁ ≠ p₂ ∧ p₃ ≠ p₄ ∧ line[ℝ, p₁, p₂] ≠ line[ℝ, p₃, p₄] ∧
    z ∈ line[ℝ, p₁, p₂] ∧ z ∈ line[ℝ, p₃, p₄]}

theorem spannedLineIntersections_def (S : Set (EuclideanSpace ℝ (Fin 2))) :
    spannedLineIntersections S =
      {z | ∃ p₁ ∈ S, ∃ p₂ ∈ S, ∃ p₃ ∈ S, ∃ p₄ ∈ S,
        p₁ ≠ p₂ ∧ p₃ ≠ p₄ ∧ line[ℝ, p₁, p₂] ≠ line[ℝ, p₃, p₄] ∧
        z ∈ line[ℝ, p₁, p₂] ∧ z ∈ line[ℝ, p₃, p₄]} := by rfl

theorem spannedLineIntersections_mono {S₁ S₂ : Set (EuclideanSpace ℝ (Fin 2))} (h : S₁ ⊆ S₂) :
    spannedLineIntersections S₁ ⊆ spannedLineIntersections S₂ := by
  rintro z ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, p₄, hp₄, rest⟩
  exact ⟨p₁, h hp₁, p₂, h hp₂, p₃, h hp₃, p₄, h hp₄, rest⟩

/-- Image of `spannedLineIntersections S` under any affine equivalence `e`. -/
theorem spannedLineIntersections_image_affineEquiv
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (S : Set (EuclideanSpace ℝ (Fin 2))) :
    spannedLineIntersections (e '' S) = e '' spannedLineIntersections S := by
  ext z
  constructor
  · rintro ⟨_, ⟨p₁, hp₁, rfl⟩, _, ⟨p₂, hp₂, rfl⟩, _, ⟨p₃, hp₃, rfl⟩, _, ⟨p₄, hp₄, rfl⟩,
      hne12, hne34, hline, hz1, hz2⟩
    refine ⟨e.symm z, ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, p₄, hp₄,
      fun h ↦ hne12 (congrArg e h), fun h ↦ hne34 (congrArg e h), ?_, ?_, ?_⟩,
      e.apply_symm_apply z⟩
    · intro heq
      apply hline
      have hmap := congrArg (AffineSubspace.map e.toAffineMap) heq
      simpa [AffineSubspace.map_span, Set.image_pair] using hmap
    · have hm : e.symm z ∈ AffineSubspace.map e.symm.toAffineMap (line[ℝ, e p₁, e p₂]) :=
        AffineSubspace.mem_map.mpr ⟨z, hz1, rfl⟩
      simpa [AffineSubspace.map_span, Set.image_pair] using hm
    · have hm : e.symm z ∈ AffineSubspace.map e.symm.toAffineMap (line[ℝ, e p₃, e p₄]) :=
        AffineSubspace.mem_map.mpr ⟨z, hz2, rfl⟩
      simpa [AffineSubspace.map_span, Set.image_pair] using hm
  · rintro ⟨w, ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, p₄, hp₄, hne12, hne34, hline, hw1, hw2⟩, rfl⟩
    refine ⟨e p₁, ⟨p₁, hp₁, rfl⟩, e p₂, ⟨p₂, hp₂, rfl⟩, e p₃, ⟨p₃, hp₃, rfl⟩,
      e p₄, ⟨p₄, hp₄, rfl⟩, e.injective.ne hne12, e.injective.ne hne34, ?_, ?_, ?_⟩
    · intro heq
      apply hline
      have hmap := congrArg (AffineSubspace.map e.symm.toAffineMap) heq
      simpa [AffineSubspace.map_span, Set.image_pair] using hmap
    · have hm : e w ∈ AffineSubspace.map e.toAffineMap (line[ℝ, p₁, p₂]) :=
        AffineSubspace.mem_map.mpr ⟨w, hw1, rfl⟩
      simpa [AffineSubspace.map_span, Set.image_pair] using hm
    · have hm : e w ∈ AffineSubspace.map e.toAffineMap (line[ℝ, p₃, p₄]) :=
        AffineSubspace.mem_map.mpr ⟨w, hw2, rfl⟩
      simpa [AffineSubspace.map_span, Set.image_pair] using hm

private lemma affineSpan_pair_inter_subsingleton {p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 2)}
    (h12 : p₁ ≠ p₂) (h34 : p₃ ≠ p₄) (hne : line[ℝ, p₁, p₂] ≠ line[ℝ, p₃, p₄]) :
    ((line[ℝ, p₁, p₂] : Set (EuclideanSpace ℝ (Fin 2))) ∩ line[ℝ, p₃, p₄]).Subsingleton := by
  intro z₁ ⟨hz₁12, hz₁34⟩ z₂ ⟨hz₂12, hz₂34⟩
  by_contra hzz
  have hcol1 : Collinear ℝ ({z₁, z₂, p₁, p₂} : Set (EuclideanSpace ℝ (Fin 2))) :=
    collinear_insert_insert_of_mem_affineSpan_pair hz₁12 hz₂12
  have hcol2 : Collinear ℝ ({z₁, z₂, p₃, p₄} : Set (EuclideanSpace ℝ (Fin 2))) :=
    collinear_insert_insert_of_mem_affineSpan_pair hz₁34 hz₂34
  have hL1 : line[ℝ, z₁, z₂] = line[ℝ, p₁, p₂] :=
    (hcol1.affineSpan_eq_of_ne (by simp) (by simp) hzz).trans
      (hcol1.affineSpan_eq_of_ne (by simp) (by simp) h12).symm
  have hL2 : line[ℝ, z₁, z₂] = line[ℝ, p₃, p₄] :=
    (hcol2.affineSpan_eq_of_ne (by simp) (by simp) hzz).trans
      (hcol2.affineSpan_eq_of_ne (by simp) (by simp) h34).symm
  exact hne (hL1.symm.trans hL2)

/-- For any finite planar set `S`, the set of pairwise line intersections
`spannedLineIntersections S` is finite. -/
theorem finite_spannedLineIntersections {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : S.Finite) :
    (spannedLineIntersections S).Finite := by
  classical
  let f : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ×
      (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →
      Set (EuclideanSpace ℝ (Fin 2)) :=
    fun q ↦ if q.1.1 ≠ q.1.2 ∧ q.2.1 ≠ q.2.2 ∧ line[ℝ, q.1.1, q.1.2] ≠ line[ℝ, q.2.1, q.2.2]
      then (line[ℝ, q.1.1, q.1.2] : Set _) ∩ line[ℝ, q.2.1, q.2.2]
      else ∅
  have hf : ∀ q ∈ (S ×ˢ S) ×ˢ (S ×ˢ S), (f q).Finite := by
    intro q _; dsimp only [f]; split_ifs with h
    · exact (affineSpan_pair_inter_subsingleton h.1 h.2.1 h.2.2).finite
    · exact Set.finite_empty
  refine (((hS.prod hS).prod (hS.prod hS)).biUnion hf).subset ?_
  intro z hz; rw [spannedLineIntersections_def] at hz
  rcases hz with ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, p₄, hp₄, h12, h34, hline, hz1, hz2⟩
  refine Set.mem_iUnion₂.mpr ⟨((p₁, p₂), (p₃, p₄)), ⟨⟨hp₁, hp₂⟩, ⟨hp₃, hp₄⟩⟩, ?_⟩
  dsimp only [f]; split_ifs with h
  · exact ⟨hz1, hz2⟩
  · exact absurd ⟨h12, h34, hline⟩ h

/-- A planar point set `S` is **very generic** (`main.tex:646`) if `S` is in affine general
position and all members of `S` together with all intersection points of distinct lines spanned by
pairs in `S` have pairwise distinct $x$-coordinates. -/
def IsVeryGeneric (S : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  EuclideanSpace.InAffineGeneralPosition S ∧
    Set.InjOn (fun p ↦ p 0) (S ∪ spannedLineIntersections S)

theorem isVeryGeneric_def (S : Set (EuclideanSpace ℝ (Fin 2))) :
    IsVeryGeneric S =
      (EuclideanSpace.InAffineGeneralPosition S ∧
        Set.InjOn (fun p ↦ p 0) (S ∪ spannedLineIntersections S)) := by rfl

@[grind =]
theorem isVeryGeneric_iff {S : Set (EuclideanSpace ℝ (Fin 2))} :
    IsVeryGeneric S ↔
      EuclideanSpace.InAffineGeneralPosition S ∧
        Set.InjOn (fun p ↦ p 0) (S ∪ spannedLineIntersections S) := by rfl

/-- Every very generic point set is planar generic. -/
theorem IsVeryGeneric.isPlanarGeneric {S : Set (EuclideanSpace ℝ (Fin 2))} (h : IsVeryGeneric S) :
    IsPlanarGeneric S :=
  ⟨h.1, fun _ hx _ hy h0 ↦ h.2 (subset_union_left hx) (subset_union_left hy) h0⟩

/-- Subset heredity of `IsVeryGeneric`. -/
theorem IsVeryGeneric.subset {S₁ S₂ : Set (EuclideanSpace ℝ (Fin 2))} (hsub : S₁ ⊆ S₂)
    (h : IsVeryGeneric S₂) : IsVeryGeneric S₁ :=
  ⟨h.1.subset hsub, h.2.mono (union_subset_union hsub (spannedLineIntersections_mono hsub))⟩

/-- Any set of size at most `1` is very generic. -/
theorem isVeryGeneric_of_subsingleton {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : S.Subsingleton) : IsVeryGeneric S := by
  refine ⟨(inAffineGeneralPosition_fin_two_iff_areaForm_ne_zero S).mpr
    (fun p hp q hq _ _ hpq _ _ ↦ absurd (hS hp hq) hpq), ?_⟩
  have hemp : spannedLineIntersections S = ∅ := by
    ext z
    simp only [spannedLineIntersections_def, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨p₁, hp₁, p₂, hp₂, _, _, _, _, hne12, -⟩
    exact hne12 (hS hp₁ hp₂)
  rw [hemp, union_empty]
  exact fun _ hx _ hy _ ↦ hS hx hy

private lemma inAffineGeneralPosition_image_affineEquiv
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (S : Set (EuclideanSpace ℝ (Fin 2))) :
    EuclideanSpace.InAffineGeneralPosition (e '' S) ↔
      EuclideanSpace.InAffineGeneralPosition S := by
  have hfwd : ∀ (f : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
      (A : Set (EuclideanSpace ℝ (Fin 2))),
      EuclideanSpace.InAffineGeneralPosition A →
        EuclideanSpace.InAffineGeneralPosition (f '' A) := by
    intro f A hA
    rw [inAffineGeneralPosition_fin_two_iff_areaForm_ne_zero] at hA ⊢
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ _ ⟨r, hr, rfl⟩ hpq hpr hqr
    have hdet : stdPlaneOrientation.areaForm (f q - f p) (f r - f p) =
        LinearMap.det f.linear.toLinearMap *
          stdPlaneOrientation.areaForm (q - p) (r - p) := by
      have hv1 : f q - f p = f.linear (q - p) := (f.toAffineMap.linear_apply_vsub q p).symm
      have hv2 : f r - f p = f.linear (r - p) := (f.toAffineMap.linear_apply_vsub r p).symm
      rw [hv1, hv2]
      exact stdPlaneOrientation.areaForm_comp_linearMap f.linear.toLinearMap (q - p) (r - p)
    rw [hdet]
    exact mul_ne_zero f.linear.isUnit_det'.ne_zero
      (hA p hp q hq r hr (fun h ↦ hpq (congrArg f h))
        (fun h ↦ hpr (congrArg f h)) (fun h ↦ hqr (congrArg f h)))
  refine ⟨fun h ↦ ?_, hfwd e S⟩
  have h' := hfwd e.symm (e '' S) h
  simpa [Set.image_image] using h'

/-- Affine equivalences whose first coordinate transforms injectively preserve `IsVeryGeneric`. -/
theorem isVeryGeneric_image_affineEquiv_iff
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hx : ∀ u v : EuclideanSpace ℝ (Fin 2), (e u) 0 = (e v) 0 ↔ u 0 = v 0)
    (S : Set (EuclideanSpace ℝ (Fin 2))) :
    IsVeryGeneric (e '' S) ↔ IsVeryGeneric S := by
  rw [isVeryGeneric_iff, isVeryGeneric_iff, inAffineGeneralPosition_image_affineEquiv,
    spannedLineIntersections_image_affineEquiv, ← Set.image_union]
  refine and_congr_right fun _ ↦ ⟨fun hinj u hu v hv huv ↦ ?_, fun hinj ↦ ?_⟩
  · exact e.injective (hinj ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ ((hx u v).mpr huv))
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
    exact congrArg e (hinj hu hv ((hx u v).mp huv))

theorem isVeryGeneric_image_add_right_iff (S : Set (EuclideanSpace ℝ (Fin 2)))
    (t : EuclideanSpace ℝ (Fin 2)) :
    IsVeryGeneric ((· + t) '' S) ↔ IsVeryGeneric S := by
  have heq : (· + t) = ⇑(AffineEquiv.vaddConst ℝ t) := by
    ext p i; simp [vadd_eq_add, add_comm]
  rw [heq]
  exact isVeryGeneric_image_affineEquiv_iff (AffineEquiv.vaddConst ℝ t)
    (fun u v ↦ by simp [vadd_eq_add]) S

/-- Affine equivalence associated to `planarAnisoScale α β` when `α ≠ 0` and `β ≠ 0`. -/
noncomputable def planarAnisoScaleAffineEquiv {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (LinearEquiv.ofLinearMap
    { toFun := planarAnisoScale α β
      map_add' := fun p q ↦ ext_fin_two.mpr ⟨by simp [mul_add], by simp [mul_add]⟩
      map_smul' := fun r p ↦ ext_fin_two.mpr ⟨by simp [mul_left_comm], by simp [mul_left_comm]⟩ }
    { toFun := planarAnisoScale α⁻¹ β⁻¹
      map_add' := fun p q ↦ ext_fin_two.mpr ⟨by simp [mul_add], by simp [mul_add]⟩
      map_smul' := fun r p ↦ ext_fin_two.mpr ⟨by simp [mul_left_comm], by simp [mul_left_comm]⟩ }
    (by ext p i; fin_cases i <;> simp [hα, hβ])
    (by ext p i; fin_cases i <;> simp [hα, hβ])).toAffineEquiv

@[simp]
theorem isVeryGeneric_image_planarAnisoScale_iff {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (S : Set (EuclideanSpace ℝ (Fin 2))) :
    IsVeryGeneric (planarAnisoScale α β '' S) ↔ IsVeryGeneric S :=
  isVeryGeneric_image_affineEquiv_iff (planarAnisoScaleAffineEquiv hα hβ)
    (fun u v ↦ by
      change planarAnisoScale α β u 0 = planarAnisoScale α β v 0 ↔ u 0 = v 0
      simp [hα]) S

/-- Affine equivalence associated to `planarVertShear m`. -/
noncomputable def planarVertShearAffineEquiv (m : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (LinearEquiv.ofLinearMap
    { toFun := planarVertShear m
      map_add' := fun p q ↦ ext_fin_two.mpr ⟨by simp, by simp; ring⟩
      map_smul' := fun r p ↦ ext_fin_two.mpr ⟨by simp, by simp; ring⟩ }
    { toFun := planarVertShear (-m)
      map_add' := fun p q ↦ ext_fin_two.mpr ⟨by simp, by simp; ring⟩
      map_smul' := fun r p ↦ ext_fin_two.mpr ⟨by simp, by simp; ring⟩ }
    (by ext p i; fin_cases i <;> simp)
    (by ext p i; fin_cases i <;> simp)).toAffineEquiv

@[simp]
theorem isVeryGeneric_image_planarVertShear_iff (m : ℝ) (S : Set (EuclideanSpace ℝ (Fin 2))) :
    IsVeryGeneric (planarVertShear m '' S) ↔ IsVeryGeneric S :=
  isVeryGeneric_image_affineEquiv_iff (planarVertShearAffineEquiv m)
    (fun u v ↦ by
      change planarVertShear m u 0 = planarVertShear m v 0 ↔ u 0 = v 0
      simp) S

end Papers.arxiv_2312_01223
