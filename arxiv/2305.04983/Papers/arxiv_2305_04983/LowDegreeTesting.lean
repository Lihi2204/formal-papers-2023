module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashanth Amireddy, Srikanth Srinivasan,
   Madhu Sudan, "Low-Degree Testing Over Grids", arXiv:2305.04983,
   https://arxiv.org/abs/2305.04983. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2305_04983.GoodMu

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Low-Degree Testing Over Symmetric Grids (`arXiv:2305.04983`, Section 4 & Section 1.2)

This module formalizes `weakDegTester`, Claim 4.3 (`claim_4_3_weakdegtest_g`), `degTester`,
Theorem 4.1 (`theorem_4_1_deg_test_single`), Theorem 1.3 (`theorem_1_3_deg_test`), and Corollary 1.4
(`corollary_1_4_kaufman_ron`) of Prashanth Amireddy, Srikanth Srinivasan, and Madhu Sudan,
*"Low-Degree Testing Over Grids"* (`arXiv:2305.04983`), strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Finset Function PaperLib PaperLib.Coding PaperLib.QueryComplexity
open scoped BigOperators ENNReal

namespace Papers.arxiv_2305_04983

lemma balancedBlock_coord_mem {F : Type*} [DecidableEq F] {S : Finset F} {t w : ℕ}
    (y : balancedBlockToSet S t w) (ij : Fin t × Fin w) : y.1 ij ∈ S := by
  rcases (y.2 : ∃ z ∈ balancedBlockFinset S t w, (fun pq ↦ (z pq).1) = y.1) with ⟨z, _, hz⟩
  rw [← hz]
  exact (z ij).2

/-- `WeakDegTest` (`main.tex` L908–915) on `(Fin n → S) → F` for `S : Finset F` of cardinality
`s ≥ 2`: samples `μ : Fin n → Fin (s^3) × Fin (d + 1)` uniformly at random, queries the `s^K`
points (`K = s^3 (d + 1)`) of `(Fin (s^3) × Fin (d + 1)) → S`, and accepts iff the restriction to
`balancedBlockToSet S (s^3) (d + 1)` has algebraic degree at most `d`. -/
def weakDegTester {F : Type*} [Field F] [DecidableEq F]
    (S : Finset F) (hs : 2 ≤ S.card) (d n : ℕ) :
    LocalTester (Fin n → S) F (S.card ^ (S.card ^ 3 * (d + 1))) :=
  let s := S.card
  let t := s ^ 3
  let K := t * (d + 1)
  have : Nonempty (Fin n → Fin t × Fin (d + 1)) := ⟨fun _ ↦ (⟨0, Nat.pow_pos (by omega)⟩, 0)⟩
  let enumSub : Fin (s ^ K) ≃ (Fin t × Fin (d + 1) → S) :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_coe, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin])
  let B_set := balancedBlockToSet S t (d + 1)
  ⟨(Cslib.Probability.PMF.uniformOfFintype (Fin n → Fin t × Fin (d + 1))).map fun μ ↦
    { queries := fun idx i ↦ enumSub idx (μ i)
      decideView := fun v ↦ by
        classical
        let g' : B_set → F := fun y ↦
          let y_s : Fin t × Fin (d + 1) → S := fun ij ↦
            ⟨y.1 ij, balancedBlock_coord_mem y ij⟩
          v (enumSub.symm y_s)
        exact decide (IsPolyDegreeLEOn B_set d g') }⟩

/-- Completeness of `weakDegTester`: accepts every `IsGridDegreeLE d f` with probability `1`. -/
theorem acceptProb_weakDegTester_of_isGridDegreeLE {F : Type*} [Field F] [DecidableEq F]
    {S : Finset F} (hs : 2 ≤ S.card) {d n : ℕ}
    {f : (Fin n → S) → F} (hf : IsGridDegreeLE d f) :
    (weakDegTester S hs d n).acceptProb f = 1 := by
  classical
  rcases hf with ⟨P, hP_deg, hP_ev⟩
  rw [NonAdaptiveTester.acceptProb_eq_one_iff]
  intro R hR
  have : Nonempty (Fin n → Fin (S.card ^ 3) × Fin (d + 1)) :=
    ⟨fun _ ↦ (⟨0, Nat.pow_pos (by omega)⟩, 0)⟩
  have hsupp :
      (Cslib.Probability.PMF.uniformOfFintype
        (Fin n → Fin (S.card ^ 3) × Fin (d + 1))).support = Set.univ :=
    Set.ext fun _ ↦ (Cslib.Probability.PMF.mem_support_uniformOfFinset_iff _ _).trans (by simp)
  dsimp only [weakDegTester] at hR
  simp only [PMF.support_map, hsupp, Set.image_univ, Set.mem_range] at hR
  rcases hR with ⟨μ, rfl⟩
  simp only [QueryRule.accepts_mk, decide_eq_true_eq]
  refine ⟨MvPolynomial.rename μ P, (MvPolynomial.totalDegree_rename_le μ P).trans hP_deg,
    fun y ↦ ?_⟩
  rw [MvPolynomial.eval_rename]
  let enumSub : Fin (S.card ^ (S.card ^ 3 * (d + 1))) ≃
      (Fin (S.card ^ 3) × Fin (d + 1) → S) :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_coe, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin])
  let y_s : Fin (S.card ^ 3) × Fin (d + 1) → S := fun ij ↦
    ⟨y.1 ij, balancedBlock_coord_mem y ij⟩
  have hcomp : (y.1 ∘ μ) = gridPointToFun (fun i ↦ y_s (μ i)) := rfl
  rw [hcomp, hP_ev (fun i ↦ y_s (μ i))]
  simp only [Function.comp_apply]
  refine congrArg f (funext fun i ↦ ?_)
  have henum : enumSub (enumSub.symm y_s) = y_s := enumSub.apply_symm_apply y_s
  exact (congrFun henum (μ i)).symm

/-- Exact rejection-probability formula for `weakDegTester`. -/
theorem rejectProb_weakDegTester_eq {F : Type*} [Field F] [DecidableEq F]
    {S : Finset F} (hs : 2 ≤ S.card) (d n : ℕ) (f : (Fin n → S) → F) :
    (weakDegTester S hs d n).rejectProb f =
      (1 / (Fintype.card (Fin n → Fin (S.card ^ 3) × Fin (d + 1)) : ℝ)) *
        ∑ μ : Fin n → Fin (S.card ^ 3) × Fin (d + 1),
          by classical exact
            if (IsPolyDegreeLEOn (balancedBlockToSet S (S.card ^ 3) (d + 1)) d
                (fun y : balancedBlockToSet S (S.card ^ 3) (d + 1) ↦
                  f (fun i ↦ ⟨y.1 (μ i), balancedBlock_coord_mem y (μ i)⟩)))
            then (0 : ℝ) else 1 := by
  classical
  let t := S.card ^ 3
  let B_set := balancedBlockToSet S t (d + 1)
  let Mu := Fin n → Fin t × Fin (d + 1)
  have : Nonempty Mu := ⟨fun _ ↦ (⟨0, Nat.pow_pos (by omega)⟩, 0)⟩
  let enumSub : Fin (S.card ^ (t * (d + 1))) ≃ (Fin t × Fin (d + 1) → S) :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_coe, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin])
  unfold weakDegTester
  rw [NonAdaptiveTester.rejectProb_map_uniformOfFintype]
  congr 1
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  simp only [QueryRule.accepts_mk, Function.comp_apply]
  have hfun_eq :
      (fun y : B_set ↦ f (fun i ↦ enumSub (enumSub.symm (fun ij ↦
        ⟨y.1 ij, balancedBlock_coord_mem y ij⟩)) (μ i))) =
      (fun y : B_set ↦ f (fun i ↦ ⟨y.1 (μ i), balancedBlock_coord_mem y (μ i)⟩)) := by
    funext y
    refine congrArg f (funext fun i ↦ ?_)
    rw [enumSub.apply_symm_apply]
  dsimp only [enumSub, B_set, t] at hfun_eq
  simp only [hfun_eq]
  by_cases hp : IsPolyDegreeLEOn B_set d (fun y : B_set ↦
      f (fun i ↦ ⟨y.1 (μ i), balancedBlock_coord_mem y (μ i)⟩)) <;> simp [B_set, t, hp]

/-- **Claim 4.3 (`clm:weakdegtestg`, Soundness of `WeakDegTest` on junta-degree-`d` functions,
Section 4 L966 & Section 4.1 L980–1048)**: for `s = S.card ≥ 2` and `K = s^3 (d + 1)`, if
`g : (Fin n → S) → F` satisfies `IsJuntaDegreeLE d g` and `¬ IsGridDegreeLE d g`, then
`1 / (K : ℝ) ^ d ≤ (weakDegTester S hs d n).rejectProb g`. -/
theorem claim_4_3_weakdegtest_g {F : Type*} [Field F] [DecidableEq F]
    {S : Finset F} (hs : 2 ≤ S.card) {d n : ℕ}
    {g : (Fin n → S) → F} (hg_junta : IsJuntaDegreeLE d g) (hg_not_deg : ¬ IsGridDegreeLE d g) :
    (1 / ((S.card ^ 3 * (d + 1) : ℕ) : ℝ) ^ d) ≤
      (weakDegTester S hs d n).rejectProb g := by
  classical
  let s := S.card
  let t := s ^ 3
  let K := t * (d + 1)
  have hK_ge8 : 8 ≤ K := by
    have ht8 : 8 ≤ t := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ s ^ 3 := Nat.pow_le_pow_left hs 3
    calc 8 = 8 * 1 := (mul_one 8).symm
      _ ≤ t * (d + 1) := Nat.mul_le_mul ht8 (by omega)
  have : NeZero K := ⟨by omega⟩
  let B_finset : Finset (Fin t × Fin (d + 1) → F) :=
    (balancedBlockFinset S t (d + 1)).image (fun y ij ↦ (y ij).1)
  have hB_coe : (B_finset : Set (Fin t × Fin (d + 1) → F)) = balancedBlockToSet S t (d + 1) :=
    coe_image_balancedBlockFinset S t (d + 1)
  obtain ⟨m_b, coord_b, _, _, hmem_b⟩ := lemma_4_2_degree_adapted_basis B_finset d
  obtain ⟨μ_star, hμ_star⟩ := exists_good_mu hs hg_junta hg_not_deg
  let restr (h : (Fin n → S) → F) (μ : Fin n → Fin t × Fin (d + 1)) :
      ↥(B_finset : Set (Fin t × Fin (d + 1) → F)) → F :=
    fun y ↦ h (fun i ↦
      ⟨y.val (μ i), balancedBlock_coord_mem ⟨y.val, hB_coe ▸ y.property⟩ (μ i)⟩)
  have hnot_deg_star : ¬ IsPolyDegreeLEOn (B_finset : Set (Fin t × Fin (d + 1) → F)) d
      (restr g μ_star) := by
    intro hdeg
    apply hμ_star
    rcases hdeg with ⟨P₀, hP₀_deg, hP₀_ev⟩
    exact ⟨P₀, hP₀_deg, fun y ↦ hP₀_ev ⟨y.1, hB_coe.symm ▸ y.2⟩⟩
  have hex_r : ∃ r_star : Fin B_finset.card,
      coord_b r_star (restr g μ_star) ≠ 0 ∧
      ¬ IsPolyDegreeLEOn (B_finset : Set (Fin t × Fin (d + 1) → F)) d (m_b r_star) := by
    by_contra hall
    push Not at hall
    refine hnot_deg_star ((hmem_b (restr g μ_star)).mpr fun r ↦ ?_)
    by_cases h0 : coord_b r (restr g μ_star) = 0
    · exact Or.inl h0
    · exact Or.inr (hall r h0)
  obtain ⟨r_star, hc_star_ne, hm_star_not_deg⟩ := hex_r
  let eK : ZMod K ≃ Fin t × Fin (d + 1) :=
    Fintype.equivOfCardEq (by
      rw [ZMod.card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin])
  let coeffFun (h : (Fin n → S) → F) (ν : Fin n → ZMod K) : F :=
    coord_b r_star (restr h (fun i ↦ eK (ν i)))
  have hcoeff_junta : IsJuntaDegreeLE d (coeffFun g) := by
    refine AddSubgroup.closure_induction
      (k := {h | PaperLib.Coding.IsJunta d h})
      (p := fun h _ ↦ IsJuntaDegreeLE d (coeffFun h))
      (fun h hh ↦ ?_)
      (by
        have h0 : coeffFun 0 = 0 := by
          ext ν
          have hr0 : restr (0 : (Fin n → S) → F) (fun i ↦ eK (ν i)) = 0 := rfl
          dsimp [coeffFun]; rw [hr0, map_zero]
        rw [h0]; exact HasJuntaDegreeLE.zero d)
      (fun h₁ h₂ _ _ ih₁ ih₂ ↦ by
        have hadd : coeffFun (h₁ + h₂) = coeffFun h₁ + coeffFun h₂ := by
          ext ν
          have hr : restr (h₁ + h₂) (fun i ↦ eK (ν i)) =
              restr h₁ (fun i ↦ eK (ν i)) + restr h₂ (fun i ↦ eK (ν i)) := rfl
          dsimp [coeffFun]; rw [hr, map_add]
        rw [hadd]; exact ih₁.add ih₂)
      (fun h _ ih ↦ by
        have hneg : coeffFun (-h) = -coeffFun h := by
          ext ν
          have hr : restr (-h) (fun i ↦ eK (ν i)) = -restr h (fun i ↦ eK (ν i)) := rfl
          dsimp [coeffFun]; rw [hr, map_neg]
        rw [hneg]; exact ih.neg)
      hg_junta
    obtain ⟨J, hJ, hdep⟩ := hh
    refine HasJuntaDegreeLE.of_isJunta ⟨J, hJ, fun ν₁ ν₂ hν ↦ ?_⟩
    dsimp [coeffFun]
    refine congrArg (coord_b r_star) (funext fun y ↦ ?_)
    dsimp [restr]
    exact hdep fun i hi ↦ Subtype.ext (congrArg y.val (congrArg eK (hν i hi)))
  have hcoeff_ne : coeffFun g ≠ 0 := by
    intro h0
    have hval := congrFun h0 (fun i ↦ eK.symm (μ_star i))
    dsimp [coeffFun] at hval
    have heK_μ : (fun i ↦ eK (eK.symm (μ_star i))) = μ_star :=
      funext fun i ↦ eK.apply_symm_apply (μ_star i)
    rw [heK_μ] at hval
    exact hc_star_ne hval
  have hsz := claim_2_7_junta_polys_sz hcoeff_junta hcoeff_ne
  rw [Fintype.card_fin] at hsz
  let Mu := Fin n → Fin t × Fin (d + 1)
  have hcard_Mu : Fintype.card Mu = K ^ n := by
    dsimp [Mu, K]
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  have hrej_count : K ^ (n - d) ≤
      (Finset.univ.filter fun μ : Mu ↦
        ¬ IsPolyDegreeLEOn (balancedBlockToSet S t (d + 1)) d
          (fun y ↦ g (fun i ↦ ⟨y.1 (μ i), balancedBlock_coord_mem y (μ i)⟩))).card := by
    refine hsz.trans ?_
    refine Finset.card_le_card_of_injOn (fun ν i ↦ eK (ν i)) (fun ν hν ↦ ?_)
      (fun _ _ _ _ hEq ↦ funext fun i ↦ eK.injective (congrFun hEq i))
    have hne_c := (Finset.mem_filter.mp hν).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hdeg ↦ ?_⟩
    have hdeg_B : IsPolyDegreeLEOn (B_finset : Set (Fin t × Fin (d + 1) → F)) d
        (restr g (fun i ↦ eK (ν i))) := by
      rcases hdeg with ⟨P₀, hP₀_deg, hP₀_ev⟩
      exact ⟨P₀, hP₀_deg, fun y ↦ hP₀_ev ⟨y.1, hB_coe ▸ y.2⟩⟩
    rcases (hmem_b _).mp hdeg_B r_star with hc0 | hm_deg
    · exact hne_c hc0
    · exact hm_star_not_deg hm_deg
  rw [rejectProb_weakDegTester_eq]
  change (1 / (K : ℝ) ^ d) ≤
    (1 / (Fintype.card Mu : ℝ)) *
      ∑ μ : Mu,
        if (IsPolyDegreeLEOn (balancedBlockToSet S t (d + 1)) d
            (fun y ↦ g (fun i ↦ ⟨y.1 (μ i), balancedBlock_coord_mem y (μ i)⟩)))
        then (0 : ℝ) else 1
  have hsum_not :
      (∑ μ : Mu,
        if (IsPolyDegreeLEOn (balancedBlockToSet S t (d + 1)) d
            (fun y ↦ g (fun i ↦ ⟨y.1 (μ i), balancedBlock_coord_mem y (μ i)⟩)))
        then (0 : ℝ) else 1) =
      ∑ μ : Mu,
        if ¬ IsPolyDegreeLEOn (balancedBlockToSet S t (d + 1)) d
            (fun y ↦ g (fun i ↦ ⟨y.1 (μ i), balancedBlock_coord_mem y (μ i)⟩))
        then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun μ _ ↦ (ite_not _ _ _).symm
  rw [hsum_not, hcard_Mu, Nat.cast_pow, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    mul_one]
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  rw [one_div_mul_eq_div, div_le_div_iff₀ (pow_pos hK_pos d) (pow_pos hK_pos n), one_mul]
  have hpow_mul : K ^ n ≤ K ^ (n - d) * K ^ d := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have hnat := hpow_mul.trans (Nat.mul_le_mul_right (K ^ d) hrej_count)
  exact_mod_cast hnat

/-- Transport `juntaDegTester` from `(Fin n → ZMod s)` to `(Fin n → S)` along an equivalence
`S ≃ ZMod S.card`. -/
def gridJuntaTester {F : Type*} [AddCommGroup F]
    (S : Finset F) (hs : 2 ≤ S.card) (d n : ℕ) :
    LocalTester (Fin n → S) F (S.card ^ min n (nobleK juntaPsi S.card d)) :=
  have : NeZero S.card := ⟨by omega⟩
  have hk : 1 ≤ nobleK juntaPsi S.card d := by
    have := (nobleW_bounds (ψ := juntaPsi) (d := d) (by decide) hs).1; omega
  let eS : S ≃ ZMod S.card := Fintype.equivOfCardEq (by rw [Fintype.card_coe, ZMod.card])
  let toS (x : Fin n → ZMod S.card) : Fin n → S := fun i ↦ eS.symm (x i)
  ⟨(juntaDegTester S.card d (nobleK juntaPsi S.card d) n hk F).dist.map
    (QueryRule.pullback toS)⟩

/-- Combined single-invocation `DegTest` (`main.tex` L897–903): runs `gridJuntaTester` and
`weakDegTester` independently and accepts iff both accept. -/
def degTester {F : Type*} [Field F] [DecidableEq F] (S : Finset F) (hs : 2 ≤ S.card) (d n : ℕ) :
    LocalTester (Fin n → S) F
      (S.card ^ min n (nobleK juntaPsi S.card d) + S.card ^ (S.card ^ 3 * (d + 1))) :=
  (gridJuntaTester S hs d n).and (weakDegTester S hs d n)

/-- Soundness rate `ε_deg(s, d) = (s d) ^ (-O(s^3 d))` of `degTester` (Theorem 4.1, `main.tex`
L933, L962, L973). -/
def degTestRate (s d : ℕ) : ℝ :=
  let K : ℕ := s ^ 3 * (d + 1)
  let ε₂ : ℝ := 1 / (4 * ((s : ℝ) ^ K) * ((K : ℝ) ^ d))
  min (juntaTestRate s d * ε₂) (1 / (2 * ((K : ℝ) ^ d)))

/-- `degTestRate s d` is strictly positive for all `s ≥ 2` and `d : ℕ`. -/
theorem degTestRate_pos {s d : ℕ} (hs : 2 ≤ s) : 0 < degTestRate s d := by
  unfold degTestRate
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hK_pos : (0 : ℝ) < ((s ^ 3 * (d + 1) : ℕ) : ℝ) := by
    have : 0 < s ^ 3 * (d + 1) := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
    exact_mod_cast this
  have h1 := juntaTestRate_pos (s := s) (d := d) hs
  exact lt_min (by positivity) (by positivity)

/-- **Theorem 4.1 (Completeness and Linear-in-Distance Soundness of `DegTest`, Section 4
L931–976)**: for any field `F`, `S : Finset F` of size `s ≥ 2`, and `d n : ℕ`, `degTester S hs d n`
makes at most `s ^ k + s ^ K = (s d) ^ O(s^3 d)` non-adaptive queries to `f : (Fin n → S) → F`,
accepts every `IsGridDegreeLE d f` with probability `1`, and rejects every `f` with probability at
least `degTestRate s d * polyDegDist d f`. -/
theorem theorem_4_1_deg_test_single {F : Type*} [Field F] [DecidableEq F]
    {S : Finset F} (hs : 2 ≤ S.card) (d n : ℕ) (f : (Fin n → S) → F) :
    (IsGridDegreeLE d f → (degTester S hs d n).acceptProb f = 1) ∧
    degTestRate S.card d * polyDegDist d f ≤ (degTester S hs d n).rejectProb f := by
  classical
  let s := S.card
  have : NeZero s := ⟨by omega⟩
  let t := s ^ 3
  let K := t * (d + 1)
  let k := nobleK juntaPsi s d
  have hk : 1 ≤ k := by
    have := (nobleW_bounds (ψ := juntaPsi) (d := d) (by decide) (show 2 ≤ s from hs)).1
    omega
  let eS : S ≃ ZMod s := Fintype.equivOfCardEq (by rw [Fintype.card_coe, ZMod.card])
  let toS (x : Fin n → ZMod s) : Fin n → S := fun i ↦ eS.symm (x i)
  let fromS (z : Fin n → S) : Fin n → ZMod s := fun i ↦ eS (z i)
  have hjunta_acc : (gridJuntaTester S hs d n).acceptProb f =
      (juntaDegTester s d k n hk F).acceptProb (f ∘ toS) := by
    unfold gridJuntaTester
    rw [NonAdaptiveTester.acceptProb_map_rule]
    rfl
  have hjunta_rej : (gridJuntaTester S hs d n).rejectProb f =
      (juntaDegTester s d k n hk F).rejectProb (f ∘ toS) := by
    rw [NonAdaptiveTester.rejectProb_eq_one_sub_acceptProb,
      NonAdaptiveTester.rejectProb_eq_one_sub_acceptProb, hjunta_acc]
  have hjunta_dist_eq : juntaDegDist d (f ∘ toS) = juntaDegDist d f := by
    have hham : ∀ g₁ g₂ : (Fin n → S) → F,
        hammingDist (g₁ ∘ toS) (g₂ ∘ toS) = hammingDist g₁ g₂ := by
      intro g₁ g₂
      unfold hammingDist
      exact Finset.card_bij (fun x _ ↦ toS x)
        (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ _ _ h ↦ funext fun i ↦ eS.symm.injective (congrFun h i))
        (fun z hz ↦ ⟨fromS z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hts : toS (fromS z) = z := funext fun i ↦ eS.symm_apply_apply (z i)
          simpa [hts] using (Finset.mem_filter.mp hz).2⟩,
          funext fun i ↦ eS.symm_apply_apply (z i)⟩)
    have hset : hammingDist (f ∘ toS) '' juntaDegFamily (Fin n) (fun _ ↦ ZMod s) F d =
        hammingDist f '' juntaDegFamily (Fin n) (fun _ ↦ S) F d := by
      ext m
      simp only [Set.mem_image]
      constructor
      · rintro ⟨Q, hQ, rfl⟩
        let Q' := Q ∘ fromS
        have hQ' : Q' ∈ juntaDegFamily (Fin n) (fun _ ↦ S) F d :=
          hQ.comp_subst (T := fun _ ↦ S) id (fun _ a ↦ eS a)
        refine ⟨Q', hQ', ?_⟩
        have h1 : Q' ∘ toS = Q :=
          funext fun x ↦ congrArg Q (funext fun i ↦ eS.apply_symm_apply (x i))
        rw [← hham f Q', h1]
      · rintro ⟨P, hP, rfl⟩
        let P' := P ∘ toS
        have hP' : P' ∈ juntaDegFamily (Fin n) (fun _ ↦ ZMod s) F d :=
          hP.comp_subst (T := fun _ ↦ ZMod s) id (fun _ a ↦ eS.symm a)
        exact ⟨P', hP', hham f P⟩
    have hcard : Fintype.card (Fin n → ZMod s) = Fintype.card (Fin n → S) := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fun, Fintype.card_coe]
    exact relDistToSet_congr hset hcard
  refine ⟨fun hf ↦ ?_, ?_⟩
  · unfold degTester
    rw [NonAdaptiveTester.acceptProb_and, hjunta_acc,
      (theorem_3_3_junta_deg_test hs (f ∘ toS)).1
        ((degree_le_implies_junta_degree_le hf).comp_subst
          (T := fun _ ↦ ZMod s) id (fun _ a ↦ eS.symm a)),
      acceptProb_weakDegTester_of_isGridDegreeLE hs hf, mul_one]
  · have hgrid_ne : (gridDegFamily (fun _ : Fin n ↦ S) d).Nonempty :=
      ⟨0, 0, by simp, fun _ ↦ by simp⟩
    have : Nonempty (Fin n → S) := by
      obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      exact ⟨fun _ ↦ ⟨a₀, ha₀⟩⟩
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    have hK_ge1 : 1 ≤ K :=
      Nat.mul_pos (Nat.pow_pos (by omega : 0 < s)) (Nat.succ_pos d)
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_ge1
    have hδ'_le1 : polyDegDist d f ≤ 1 := relDistToSet_le_one f hgrid_ne
    have hδ'_nn : 0 ≤ polyDegDist d f := relDistToSet_nonneg f _
    let ε₂ : ℝ := 1 / (4 * ((s : ℝ) ^ K) * ((K : ℝ) ^ d))
    have hε₂_pos : 0 < ε₂ := by dsimp [ε₂]; positivity
    have hε₂_le1 : ε₂ ≤ 1 := by
      dsimp [ε₂]
      rw [div_le_one (by positivity)]
      have h1 : (1 : ℝ) ≤ (s : ℝ) ^ K := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ s))
      have h2 : (1 : ℝ) ≤ (K : ℝ) ^ d := one_le_pow₀ (by exact_mod_cast hK_ge1)
      nlinarith
    have hrate_le_left : degTestRate s d ≤ juntaTestRate s d * ε₂ := by
      unfold degTestRate; exact min_le_left _ _
    have hrate_le_right : degTestRate s d ≤ 1 / (2 * ((K : ℝ) ^ d)) := by
      unfold degTestRate; exact min_le_right _ _
    have hrate_le_junta : degTestRate s d ≤ juntaTestRate s d := by
      calc degTestRate s d ≤ juntaTestRate s d * ε₂ := hrate_le_left
        _ ≤ juntaTestRate s d * 1 :=
            mul_le_mul_of_nonneg_left hε₂_le1 (juntaTestRate_pos hs).le
        _ = juntaTestRate s d := mul_one _
    obtain ⟨g, hg_junta, hg_dist⟩ :=
      exists_mem_relDistToSet_eq f (juntaDegFamily_nonempty (Fin n) (fun _ ↦ S) F d)
    change IsJuntaDegreeLE d g at hg_junta
    change relDist f g = juntaDegDist d f at hg_dist
    have hjunta_sound : juntaTestRate s d * juntaDegDist d f ≤
      (degTester S hs d n).rejectProb f := by
      calc juntaTestRate s d * juntaDegDist d f
        _ = juntaTestRate s d * juntaDegDist d (f ∘ toS) := by rw [hjunta_dist_eq]
        _ ≤ (juntaDegTester s d k n hk F).rejectProb (f ∘ toS) :=
            (theorem_3_3_junta_deg_test hs (f ∘ toS)).2
        _ = (gridJuntaTester S hs d n).rejectProb f := hjunta_rej.symm
        _ ≤ (degTester S hs d n).rejectProb f :=
            NonAdaptiveTester.rejectProb_and_ge_left _ _ f
    by_cases hcase2 : ε₂ < juntaDegDist d f
    · have hj_pos := juntaTestRate_pos (s := s) (d := d) hs
      calc degTestRate s d * polyDegDist d f
        _ ≤ (juntaTestRate s d * ε₂) * 1 :=
            mul_le_mul hrate_le_left hδ'_le1 hδ'_nn (by positivity)
        _ ≤ juntaTestRate s d * juntaDegDist d f := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_left hcase2.le hj_pos.le
        _ ≤ (degTester S hs d n).rejectProb f := hjunta_sound
    · push Not at hcase2
      by_cases hcase3 : IsGridDegreeLE d g
      · have hpoly_le_junta : polyDegDist d f ≤ juntaDegDist d f := by
          rw [← hg_dist]
          exact relDistToSet_le_of_mem f hcase3
        calc degTestRate s d * polyDegDist d f
          _ ≤ juntaTestRate s d * juntaDegDist d f :=
              mul_le_mul hrate_le_junta hpoly_le_junta hδ'_nn (juntaTestRate_pos hs).le
          _ ≤ (degTester S hs d n).rejectProb f := hjunta_sound
      · let E : Finset (Fin n → S) := Finset.univ.filter fun x ↦ f x ≠ g x
        have hE_dens : (E.card : ℝ) / ((s : ℝ) ^ n) = juntaDegDist d f := by
          rw [← hg_dist, relDist_eq_div]
          unfold hammingDist
          rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, Nat.cast_pow]
        let Mu := Fin n → Fin t × Fin (d + 1)
        let B_fin := balancedBlockFinset S t (d + 1)
        have hbal_unif : ∀ y ∈ B_fin,
            ((Finset.univ.filter fun μ : Mu ↦ (fun i ↦ y (μ i)) ∈ E).card : ℝ) /
              (Fintype.card Mu : ℝ) = (E.card : ℝ) / ((s : ℝ) ^ n) := by
          intro y hy
          have hy_cols := (Finset.mem_filter.mp hy).2
          have hcnt_a : ∀ a : S,
              (Finset.univ.filter fun ij : Fin t × Fin (d + 1) ↦ y ij = a).card =
                (d + 1) * s ^ 2 := by
            intro a
            rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
            have hcol_c : ∀ col : Fin (d + 1),
                (∑ row : Fin t, if y (row, col) = a then 1 else 0) = s ^ 2 := by
              intro col
              rw [← Finset.card_filter, ((Finset.mem_filter.mp (hy_cols col)).2.2 a)]
              dsimp [t]; rw [show s ^ 3 = s * s ^ 2 by ring, Nat.mul_div_cancel_left _ (by omega)]
            simp_rw [hcol_c]
            rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
          have hfiber_x : ∀ x : Fin n → S,
              (Finset.univ.filter fun μ : Mu ↦ (fun i ↦ y (μ i)) = x).card =
                ((d + 1) * s ^ 2) ^ n := by
            intro x
            have hpi : (Finset.univ.filter fun μ : Fin n → Fin t × Fin (d + 1) ↦
                  (fun i ↦ y (μ i)) = x) =
                Fintype.piFinset (fun i : Fin n ↦
                  Finset.univ.filter fun ij : Fin t × Fin (d + 1) ↦ y ij = x i) := by
              ext μ
              rw [Finset.mem_filter, Fintype.mem_piFinset]
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun h i ↦ congrFun h i, fun h ↦ funext h⟩
            rw [hpi, Fintype.card_piFinset]
            simp_rw [hcnt_a]
            rw [Finset.prod_const, Finset.card_fin]
          have hhit_E : (Finset.univ.filter fun μ : Mu ↦ (fun i ↦ y (μ i)) ∈ E).card =
              E.card * ((d + 1) * s ^ 2) ^ n := by
            have hbi : (Finset.univ.filter fun μ : Mu ↦ (fun i ↦ y (μ i)) ∈ E) =
                E.biUnion (fun x ↦ Finset.univ.filter fun μ : Mu ↦ (fun i ↦ y (μ i)) = x) := by
              ext μ; simp
            rw [hbi, Finset.card_biUnion]
            · trans (∑ _x ∈ E, ((d + 1) * s ^ 2) ^ n)
              · exact Finset.sum_congr rfl fun x _ ↦ hfiber_x x
              · rw [Finset.sum_const, smul_eq_mul]
            · intro x₁ _ x₂ _ hne
              dsimp only [Function.onFun]; rw [Finset.disjoint_left]
              intro μ h1 h2
              exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
          have hcard_Mu : Fintype.card Mu = s ^ n * ((d + 1) * s ^ 2) ^ n := by
            dsimp [Mu]
            rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
              Fintype.card_fin, Fintype.card_fin, ← mul_pow]
            congr 1; dsimp [t]; ring
          rw [hhit_E, hcard_Mu]
          push_cast
          exact mul_div_mul_right _ _ (by positivity)
        have hweak_diff : (weakDegTester S hs d n).rejectProb g -
            (weakDegTester S hs d n).rejectProb f ≤ ((s : ℝ) ^ K) * juntaDegDist d f := by
          rw [rejectProb_weakDegTester_eq, rejectProb_weakDegTester_eq, ← mul_sub,
            ← Finset.sum_sub_distrib]
          let B_set := balancedBlockToSet S t (d + 1)
          have hpt : ∀ μ : Mu,
              (if IsPolyDegreeLEOn B_set d (fun y : B_set ↦
                  g (fun i ↦ ⟨y.1 (μ i), balancedBlock_coord_mem y (μ i)⟩))
                then (0 : ℝ) else 1) -
              (if IsPolyDegreeLEOn B_set d (fun y : B_set ↦
                  f (fun i ↦ ⟨y.1 (μ i), balancedBlock_coord_mem y (μ i)⟩))
                then (0 : ℝ) else 1) ≤
              ∑ y ∈ B_fin, if (fun i ↦ y (μ i)) ∈ E then (1 : ℝ) else 0 := by
            intro μ
            let g_μ : B_set → F := fun y ↦
              g (fun i ↦ ⟨y.1 (μ i), balancedBlock_coord_mem y (μ i)⟩)
            let f_μ : B_set → F := fun y ↦
              f (fun i ↦ ⟨y.1 (μ i), balancedBlock_coord_mem y (μ i)⟩)
            change (if IsPolyDegreeLEOn B_set d g_μ then (0 : ℝ) else 1) -
                (if IsPolyDegreeLEOn B_set d f_μ then (0 : ℝ) else 1) ≤ _
            by_cases hhit : ∃ y ∈ B_fin, (fun i ↦ y (μ i)) ∈ E
            · rcases hhit with ⟨y₀, hy₀, hE₀⟩
              have hge1 : (1 : ℝ) ≤ ∑ y ∈ B_fin, if (fun i ↦ y (μ i)) ∈ E then (1 : ℝ) else 0 := by
                have hsingle := Finset.single_le_sum
                  (f := fun y ↦ if (fun i ↦ y (μ i)) ∈ E then (1 : ℝ) else 0)
                  (fun _ _ ↦ by split_ifs <;> norm_num) hy₀
                simpa [hE₀] using hsingle
              have hle1 :
                  (if IsPolyDegreeLEOn B_set d g_μ then (0 : ℝ) else 1) -
                  (if IsPolyDegreeLEOn B_set d f_μ then (0 : ℝ) else 1) ≤ 1 := by
                split_ifs <;> norm_num
              exact hle1.trans hge1
            · push Not at hhit
              have hfun_eq : g_μ = f_μ := by
                funext y
                rcases (y.2 : ∃ z ∈ balancedBlockFinset S t (d + 1),
                    (fun pq ↦ (z pq).1) = y.1) with ⟨z, hz_B, hzy⟩
                have hnotE := hhit z hz_B
                simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnotE
                have hpt_eq : (fun i ↦ (⟨y.1 (μ i), balancedBlock_coord_mem y (μ i)⟩ : S)) =
                    (fun i ↦ z (μ i)) :=
                  funext fun i ↦ Subtype.ext (congrFun hzy (μ i)).symm
                dsimp only [g_μ, f_μ]
                rw [hpt_eq, hnotE]
              rw [hfun_eq, sub_self]
              exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
          have hsum_le := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum (s := (Finset.univ : Finset Mu)) fun μ _ ↦ hpt μ)
            (by positivity : (0 : ℝ) ≤ 1 / (Fintype.card Mu : ℝ))
          refine hsum_le.trans ?_
          rw [Finset.sum_comm, Finset.mul_sum]
          have hB_card_le : (B_fin.card : ℝ) ≤ ((s : ℝ) ^ K) := by
            have h1 : B_fin.card ≤ Fintype.card (Fin t × Fin (d + 1) → S) :=
              Finset.card_le_univ B_fin
            rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_prod, Fintype.card_fin,
              Fintype.card_fin] at h1
            exact_mod_cast h1
          calc ∑ y ∈ B_fin, (1 / (Fintype.card Mu : ℝ)) *
                ∑ μ : Mu, (if (fun i ↦ y (μ i)) ∈ E then (1 : ℝ) else 0)
            _ = ∑ _y ∈ B_fin, juntaDegDist d f := by
                refine Finset.sum_congr rfl fun y hy ↦ ?_
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
                  one_div_mul_eq_div, hbal_unif y hy, hE_dens]
            _ = (B_fin.card : ℝ) * juntaDegDist d f := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ((s : ℝ) ^ K) * juntaDegDist d f :=
                mul_le_mul_of_nonneg_right hB_card_le (relDistToSet_nonneg _ _)
        have hweak_g := claim_4_3_weakdegtest_g hs hg_junta hcase3
        change (1 / (K : ℝ) ^ d) ≤ _ at hweak_g
        have hsK_ε2 : ((s : ℝ) ^ K) * juntaDegDist d f ≤ 1 / (4 * ((K : ℝ) ^ d)) := by
          calc ((s : ℝ) ^ K) * juntaDegDist d f
            _ ≤ ((s : ℝ) ^ K) * ε₂ := mul_le_mul_of_nonneg_left hcase2 (by positivity)
            _ = 1 / (4 * ((K : ℝ) ^ d)) := by dsimp [ε₂]; field_simp
        have hweak_f : 1 / (2 * ((K : ℝ) ^ d)) ≤ (weakDegTester S hs d n).rejectProb f := by
          have h1 : 1 / (2 * ((K : ℝ) ^ d)) ≤
              1 / ((K : ℝ) ^ d) - 1 / (4 * ((K : ℝ) ^ d)) := by
            field_simp
            linarith
          linarith
        calc degTestRate s d * polyDegDist d f
          _ ≤ (1 / (2 * ((K : ℝ) ^ d))) * 1 :=
              mul_le_mul hrate_le_right hδ'_le1 hδ'_nn (by positivity)
          _ = 1 / (2 * ((K : ℝ) ^ d)) := mul_one _
          _ ≤ (weakDegTester S hs d n).rejectProb f := hweak_f
          _ ≤ (degTester S hs d n).rejectProb f :=
              NonAdaptiveTester.rejectProb_and_ge_right _ _ f

/-- Explicit query-complexity bound `degTestQueryComplexity s d = (s d) ^ O(s^3 d)` independent of
`n` for Theorem 1.3 (`main.tex` L116). -/
def degTestQueryComplexity (s d : ℕ) : ℕ :=
  if s < 2 then 1
  else
    ⌈1 / degTestRate s d⌉₊ *
      (s ^ nobleK juntaPsi s d + s ^ (s ^ 3 * (d + 1)))

/-- **Theorem 1.3 (`thm:deg-test`, Low-Degree Testing Over Symmetric Grids, Section 1.1 L116 &
Section 4 L927)**: for any field `F`, any nonempty finite subset `S : Finset F` of cardinality `s`,
and any `d n : ℕ`, the family `gridDegFamily (fun _ : Fin n ↦ S) d` of degree-`d` functions
`S^n → F` is non-adaptively (and adaptively) one-sided locally testable with
`degTestQueryComplexity S.card d = O_{s, d}(1)` queries (independent of `n`). -/
theorem theorem_1_3_deg_test {F : Type*} [Field F] [DecidableEq F]
    {S : Finset F} (hS : S.Nonempty) (d n : ℕ) :
    IsNonAdaptiveQLocallyTestable (gridDegFamily (fun _ : Fin n ↦ S) d)
      (degTestQueryComplexity S.card d) ∧
    IsQLocallyTestable (gridDegFamily (fun _ : Fin n ↦ S) d)
      (degTestQueryComplexity S.card d) := by
  classical
  have hna : IsNonAdaptiveQLocallyTestable (gridDegFamily (fun _ : Fin n ↦ S) d)
      (degTestQueryComplexity S.card d) := by
    have : Nonempty (Fin n → S) := ⟨fun _ ↦ ⟨hS.choose, hS.choose_spec⟩⟩
    by_cases hs2 : S.card < 2
    · unfold degTestQueryComplexity
      simp only [hs2, ↓reduceIte]
      have hsub : Subsingleton S :=
        Fintype.card_le_one_iff_subsingleton.mp (by rw [Fintype.card_coe]; omega)
      have hall_deg : ∀ f : (Fin n → S) → F, f ∈ gridDegFamily (fun _ : Fin n ↦ S) d := by
        intro f
        let x₀ : Fin n → S := fun _ ↦ ⟨hS.choose, hS.choose_spec⟩
        refine ⟨MvPolynomial.C (f x₀), by simp, fun x ↦ ?_⟩
        rw [MvPolynomial.eval_C]
        exact congrArg f (funext fun i ↦ @Subsingleton.elim S hsub _ _)
      refine ⟨⟨PMF.pure ⟨fun _ ↦ fun _ ↦ ⟨hS.choose, hS.choose_spec⟩, fun _ ↦ true⟩⟩,
        fun _ _ ↦ by simp,
        fun f hf ↦ False.elim (hf (hall_deg f))⟩
    · push Not at hs2
      unfold degTestQueryComplexity
      simp only [not_lt.mpr hs2, ↓reduceIte]
      let m_rep := ⌈1 / degTestRate S.card d⌉₊
      let T₀ := degTester S hs2 d n
      let T_rep := T₀.repeatAll m_rep
      have hq_le : m_rep * (S.card ^ min n (nobleK juntaPsi S.card d) +
          S.card ^ (S.card ^ 3 * (d + 1))) ≤
          m_rep * (S.card ^ nobleK juntaPsi S.card d +
            S.card ^ (S.card ^ 3 * (d + 1))) :=
        Nat.mul_le_mul_left m_rep (Nat.add_le_add_right
          (Nat.pow_le_pow_right (by omega) (Nat.min_le_right _ _)) _)
      refine ⟨T_rep.padQueries hq_le, fun f hf ↦ ?_, fun f _ ↦ ?_⟩
      · rw [NonAdaptiveTester.acceptProb_padQueries, NonAdaptiveTester.acceptProb_repeatAll,
          (theorem_4_1_deg_test_single hs2 d n f).1 hf, one_pow]
      · rw [NonAdaptiveTester.rejectProb_padQueries]
        have hgrid_ne : (gridDegFamily (fun _ : Fin n ↦ S) d).Nonempty :=
          ⟨0, 0, by simp, fun _ ↦ by simp⟩
        exact NonAdaptiveTester.rejectProb_repeatAll_ge_half T₀
          (degTestRate_pos hs2)
          (relDistToSet_nonneg f _)
          (relDistToSet_le_one f hgrid_ne)
          (Nat.le_ceil _)
          (theorem_4_1_deg_test_single hs2 d n f).2
  exact ⟨hna, hna.toAdaptive⟩

/-- **Corollary 1.4 (`KaufRon`, Kaufman–Ron Finite-Field Low-Degree Testing as a Special Case of
Theorem 1.3, Section 1.1 L123)**: for any finite field `Fq` and `d n : ℕ`, the family of degree-`d`
polynomial functions `(Fin n → Fq) → Fq` is non-adaptively (and adaptively) one-sided locally
testable in `degTestQueryComplexity (Fintype.card Fq) d = (q d) ^ O(q^3 d)` queries. -/
theorem corollary_1_4_kaufman_ron (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (d n : ℕ) :
    let S_full : Finset Fq := Finset.univ
    IsNonAdaptiveQLocallyTestable (gridDegFamily (fun _ : Fin n ↦ S_full) d)
      (degTestQueryComplexity (Fintype.card Fq) d) ∧
    IsQLocallyTestable (gridDegFamily (fun _ : Fin n ↦ S_full) d)
      (degTestQueryComplexity (Fintype.card Fq) d) := by
  simpa [Finset.card_univ] using
    theorem_1_3_deg_test (S := (Finset.univ : Finset Fq)) ⟨0, Finset.mem_univ 0⟩ d n

end Papers.arxiv_2305_04983
