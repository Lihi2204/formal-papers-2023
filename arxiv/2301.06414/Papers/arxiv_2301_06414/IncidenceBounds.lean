module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conrad Crowley, Marco Vitturi,
   "A conditional bound on sphere tangencies in all dimensions", arXiv:2301.06414,
   https://arxiv.org/abs/2301.06414v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.RealAlgebraic.MilnorThom
public import PaperLib.Geometry.Discrete.PolynomialPartitionCore.VarietyPartitioning
public import Papers.arxiv_2301_06414.IncidencePartition

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.Topology.ConnectedComponents

/-!
# Sections 3.1–3.2 Incidence Bounds ($|I_1|$, $|I_3|$, and $|I_4|$)

Formalizes the three incidence-partition bounds from Sections 3.1 and 3.2 of Conrad Crowley and
Marco Vitturi, *A conditional bound on sphere tangencies in all dimensions* (`arXiv:2301.06414`):
the off-locus zero-set incidence bound $|I_3| \le 2 B |\mathscr{C} \setminus \mathscr{C}_{Z(P)}|$,
the 1-to-1 recall of Guth's variety polynomial partitioning theorem (`Theorem 2`) and the cellular
bounds on $|I_1|$ (`exists_partitioning_poly_I1_bound` and
`exists_partitioning_poly_I1_trivial_bound` for `Remark 1`), and the iterative vertical-derivative
bound on $|I_4|$.

## Main declarations

* **Off-locus zero-set incidence bound (`|I₃|`, Section 3.1)**:
  `Papers.arxiv_2301_06414.liftedIncidentNeighborsOnZeroLocus`,
  `Papers.arxiv_2301_06414.liftedIncidentNeighborsOnZeroLocus_def`,
  `Papers.arxiv_2301_06414.mem_liftedIncidentNeighborsOnZeroLocus_iff`,
  `Papers.arxiv_2301_06414.card_I3_le_two_mul_sum`,
  `Papers.arxiv_2301_06414.card_I3_le`.
* **Theorem 2 recall and cellular partitioning bounds (`|I₁|`, Section 3.1)**:
  `Papers.arxiv_2301_06414.guth_variety_polynomial_partitioning`,
  `Papers.arxiv_2301_06414.guthConst`,
  `Papers.arxiv_2301_06414.guthConst_def`,
  `Papers.arxiv_2301_06414.one_le_guthConst`,
  `Papers.arxiv_2301_06414.exists_partitioning_poly_I1_bound`,
  `Papers.arxiv_2301_06414.exists_partitioning_poly_I1_trivial_bound`.
* **Algebraic vertical-derivative bound (`|I₄|`, Section 3.2)**:
  `Papers.arxiv_2301_06414.card_sdiff_spheresOnZeroLocus_le`,
  `Papers.arxiv_2301_06414.card_liftedIncidencePairs_spheresOnZeroLocus_le`.

## Source correspondence

Formalizes Sections 3.1 and 3.2 of `sphere_tangencies.tex`:
- Section 3.1 (`Theorem 2`, , lines 170–172):
  `guth_variety_polynomial_partitioning`.
- Section 3.1 (`|I₁|` cellular bounds, lines 180–192, and `Remark 1`, lines 104–106):
  `guthConst`, `one_le_guthConst`, `exists_partitioning_poly_I1_bound`,
  `exists_partitioning_poly_I1_trivial_bound`.
- Section 3.1 (`|I₃|` off-locus bound, lines 201–221):
  `liftedIncidentNeighborsOnZeroLocus`, `card_I3_le_two_mul_sum`, `card_I3_le`.
- Section 3.2 (`|I₄|` iterative vertical-derivative bound, lines 223–250):
  `card_sdiff_spheresOnZeroLocus_le`, `card_liftedIncidencePairs_spheresOnZeroLocus_le`.
- See `Papers/arxiv_2301_06414/IncidenceErrata.lean` for the sharpness and statement-discrepancy
  witnesses covering `\eqref{eq:I_3_sum}` (line 205) and line 241.
-/

public section

namespace Papers.arxiv_2301_06414

open EuclideanGeometry EuclideanGeometry.Sphere MvPolynomial PaperLib

/-! ### Derivative degree helper -/

section Helpers

private lemma totalDegree_pderiv_lt {σ : Type*} {p : MvPolynomial σ ℝ} {i : σ}
    (hp : pderiv i p ≠ 0) : (pderiv i p).totalDegree < p.totalDegree := by
  classical
  obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.mpr hp
  have hterm : ∀ m ∈ (pderiv i p).support, (m.sum fun _ e ↦ e) < p.totalDegree := fun m hm ↦ by
    have hcoeff : (pderiv i p).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    rw [MvPolynomial.coeff_pderiv] at hcoeff
    have hle := MvPolynomial.le_totalDegree
      (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hcoeff))
    have hsum : (m + Finsupp.single i 1).sum (fun _ e ↦ e) = (m.sum fun _ e ↦ e) + 1 := by
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
    omega
  exact (Finset.sup_lt_iff (lt_of_le_of_lt (Nat.zero_le _) (hterm m₀ hm₀))).mpr hterm

end Helpers

/-! ### Off-locus zero-set incidence bound (`|I₃|`, Section 3.1) -/

section OffLocusI3

variable {n : ℕ}

/-- The finset of lifted spheres `B' ∈ liftedFinset hn 𝒞` distinct from `betaLift hn σ` whose
intersection with `betaLift hn σ` meets `{z | eval z P = 0}`. -/
noncomputable def liftedIncidentNeighborsOnZeroLocus (hn : 1 ≤ n)
    (𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n))))
    (P : MvPolynomial (Fin (2 * n - 1)) ℝ) (σ : Sphere (EuclideanSpace ℝ (Fin n))) :
    Finset (Set (Fin (2 * n - 1) → ℝ)) := by
  classical
  exact (liftedFinset hn 𝒞).filter fun B' ↦
    B' ≠ betaLift hn σ ∧ ∃ z ∈ betaLift hn σ ∩ B', eval z P = 0

/-- Definitional membership characterization of `liftedIncidentNeighborsOnZeroLocus`. -/
theorem liftedIncidentNeighborsOnZeroLocus_def (hn : 1 ≤ n)
    (𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n))))
    (P : MvPolynomial (Fin (2 * n - 1)) ℝ) (σ : Sphere (EuclideanSpace ℝ (Fin n))) :
    ∀ B', B' ∈ liftedIncidentNeighborsOnZeroLocus hn 𝒞 P σ ↔
      B' ∈ liftedFinset hn 𝒞 ∧ B' ≠ betaLift hn σ ∧
        ∃ z ∈ betaLift hn σ ∩ B', eval z P = 0 := by
  classical intro B'; unfold liftedIncidentNeighborsOnZeroLocus; rw [Finset.mem_filter]

@[simp, grind =]
theorem mem_liftedIncidentNeighborsOnZeroLocus_iff (hn : 1 ≤ n)
    {𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n)))}
    {P : MvPolynomial (Fin (2 * n - 1)) ℝ} {σ : Sphere (EuclideanSpace ℝ (Fin n))}
    {B' : Set (Fin (2 * n - 1) → ℝ)} :
    B' ∈ liftedIncidentNeighborsOnZeroLocus hn 𝒞 P σ ↔
      B' ∈ liftedFinset hn 𝒞 ∧ B' ≠ betaLift hn σ ∧
        ∃ z ∈ betaLift hn σ ∩ B', eval z P = 0 :=
  liftedIncidentNeighborsOnZeroLocus_def hn 𝒞 P σ B'

/-- Union bound for off-locus zero-set incidences:
`|I_{Z(P)}(𝒞) \ I(𝒞_{Z(P)})| ≤ 2 * ∑_{σ ∈ 𝒞 \ 𝒞_{Z(P)}} |liftedIncidentNeighborsOnZeroLocus|`. -/
theorem card_I3_le_two_mul_sum (hn : 2 ≤ n)
    {𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n)))}
    {P : MvPolynomial (Fin (2 * n - 1)) ℝ} :
    ((liftedIncidencePairsOnZeroLocus (by omega) 𝒞 P \
        liftedIncidencePairs (by omega) (spheresOnZeroLocus (by omega) 𝒞 P)).card : ℝ) ≤
      2 * ∑ σ ∈ spheresNotOnZeroLocus (by omega) 𝒞 P,
        ((liftedIncidentNeighborsOnZeroLocus (by omega) 𝒞 P σ).card : ℝ) := by
  classical
  have hn1 : 1 ≤ n := by omega
  let 𝒞_Z := spheresOnZeroLocus hn1 𝒞 P
  let I₃ := liftedIncidencePairsOnZeroLocus hn1 𝒞 P \ liftedIncidencePairs hn1 𝒞_Z
  let I₃L := I₃.filter fun p ↦ p.1 ∉ liftedFinset hn1 𝒞_Z
  let I₃R := I₃.filter fun p ↦ p.2 ∉ liftedFinset hn1 𝒞_Z
  have hcov : I₃ ⊆ I₃L ∪ I₃R := fun p hp ↦ by
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases h1 : p.1 ∈ liftedFinset hn1 𝒞_Z
    · by_cases h2 : p.2 ∈ liftedFinset hn1 𝒞_Z
      · have hinc := (mem_liftedIncidencePairs_iff hn1).mp
          ((mem_liftedIncidencePairsOnZeroLocus_iff hn1).mp (Finset.mem_sdiff.mp hp).1).1
        exact ((Finset.mem_sdiff.mp hp).2
          ((mem_liftedIncidencePairs_iff hn1).mpr ⟨h1, h2, hinc.2.2.1, hinc.2.2.2⟩)).elim
      · exact Or.inr ⟨hp, h2⟩
    · exact Or.inl ⟨hp, h1⟩
  have hsymm : ∀ p : Set (Fin (2 * n - 1) → ℝ) × Set (Fin (2 * n - 1) → ℝ),
      p ∈ I₃ ↔ p.swap ∈ I₃ := fun ⟨B₁, B₂⟩ ↦ by
    simp only [I₃, Finset.mem_sdiff, mem_liftedIncidencePairsOnZeroLocus_iff hn1,
      mem_liftedIncidencePairs_iff hn1, Prod.swap_prod_mk, Set.inter_comm B₁ B₂,
      ne_comm (a := B₁) (b := B₂), and_left_comm, and_comm]
  have hcard_LR : I₃R.card = I₃L.card := by
    refine Finset.card_bij (fun p _ ↦ p.swap) ?_ (fun _ _ _ _ h ↦ Prod.swap_inj.mp h) ?_
    · intro p hp; rw [Finset.mem_filter] at hp ⊢; exact ⟨(hsymm p).mp hp.1, by simpa using hp.2⟩
    · intro p hp; rw [Finset.mem_filter] at hp
      exact ⟨p.swap, Finset.mem_filter.mpr ⟨(hsymm p).mp hp.1, by simpa using hp.2⟩,
        Prod.swap_swap p⟩
  have hcard_split : I₃.card ≤ 2 * I₃L.card := by
    have h1 := (Finset.card_le_card hcov).trans (Finset.card_union_le I₃L I₃R); omega
  let target := (spheresNotOnZeroLocus hn1 𝒞 P).sigma fun σ ↦
    liftedIncidentNeighborsOnZeroLocus hn1 𝒞 P σ
  have hmap : ∀ p ∈ I₃L, ∃ σ ∈ spheresNotOnZeroLocus hn1 𝒞 P, betaLift hn1 σ = p.1 := by
    intro ⟨B₁, B₂⟩ hp; rw [Finset.mem_filter] at hp
    have hp_inc :=
      (mem_liftedIncidencePairsOnZeroLocus_iff hn1).mp (Finset.mem_sdiff.mp hp.1).1 |>.1
    obtain ⟨σ, hσ, rfl⟩ :=
      (mem_liftedFinset_iff hn1).mp ((mem_liftedIncidencePairs_iff hn1).mp hp_inc).1
    exact ⟨σ, (mem_spheresNotOnZeroLocus_iff hn1).mpr
      ⟨hσ, fun hc ↦ hp.2 ((mem_liftedFinset_iff hn1).mpr ⟨σ, hc, rfl⟩)⟩, rfl⟩
  let φ : Set (Fin (2 * n - 1) → ℝ) × Set (Fin (2 * n - 1) → ℝ) →
      Σ _ : Sphere (EuclideanSpace ℝ (Fin n)), Set (Fin (2 * n - 1) → ℝ) := fun p ↦
    ⟨if h : ∃ σ ∈ spheresNotOnZeroLocus hn1 𝒞 P, betaLift hn1 σ = p.1 then h.choose else ⟨0, 1⟩,
      p.2⟩
  have hφ_eq : ∀ {p} (hp : p ∈ I₃L), φ p = ⟨(hmap p hp).choose, p.2⟩ := fun {p} hp ↦ by
    dsimp only [φ]
    split_ifs with h
    · rfl
    · exact (h (hmap p hp)).elim
  have hcard_L : I₃L.card ≤ target.card := by
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · intro ⟨B₁, B₂⟩ hp
      rw [Finset.mem_coe] at hp
      have hex := hmap (B₁, B₂) hp
      rw [Finset.mem_coe, Finset.mem_sigma, hφ_eq hp]
      rw [Finset.mem_filter] at hp
      have hp_loc := (mem_liftedIncidencePairsOnZeroLocus_iff hn1).mp (Finset.mem_sdiff.mp hp.1).1
      have hp_inc := (mem_liftedIncidencePairs_iff hn1).mp hp_loc.1
      refine ⟨hex.choose_spec.1, (mem_liftedIncidentNeighborsOnZeroLocus_iff hn1).mpr
        ⟨hp_inc.2.1, ?_⟩⟩
      rw [show betaLift hn1 hex.choose = B₁ from hex.choose_spec.2]
      exact ⟨hp_inc.2.2.1.symm, hp_loc.2⟩
    · intro ⟨B₁, B₂⟩ hp₁ ⟨B₁', B₂'⟩ hp₂ heq
      rw [Finset.mem_coe] at hp₁ hp₂
      rw [hφ_eq hp₁, hφ_eq hp₂] at heq
      have hfst : (hmap (B₁, B₂) hp₁).choose = (hmap (B₁', B₂') hp₂).choose :=
        congrArg Sigma.fst heq
      have hsnd : B₂ = B₂' := by simpa [hfst] using (Sigma.ext_iff.mp heq).2
      have h1 : betaLift hn1 (hmap (B₁, B₂) hp₁).choose = B₁ := (hmap (B₁, B₂) hp₁).choose_spec.2
      have h2 : betaLift hn1 (hmap (B₁', B₂') hp₂).choose = B₁' :=
        (hmap (B₁', B₂') hp₂).choose_spec.2
      exact Prod.ext (by rw [← h1, ← h2, hfst]) hsnd
  have hcard_target : target.card = ∑ σ ∈ spheresNotOnZeroLocus hn1 𝒞 P,
      (liftedIncidentNeighborsOnZeroLocus hn1 𝒞 P σ).card := by simp [target]
  exact_mod_cast hcard_split.trans (Nat.mul_le_mul_left 2 (hcard_L.trans_eq hcard_target))

/-- Non-degeneracy bound on off-locus zero-set incidences: when `2 * P.totalDegree ≤ D`,
`|I_{Z(P)}(𝒞) \ I(𝒞_{Z(P)})| ≤ 2 * B * |𝒞 \ 𝒞_{Z(P)}|`. -/
theorem card_I3_le {n D : ℕ} (hn : 2 ≤ n) (hD : 1 ≤ D) {B : ℝ}
    {𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n)))}
    (hpos : ∀ σ ∈ 𝒞, 0 < σ.radius) (hnd : IsNonDegenerate 𝒞 B (D : ℝ))
    {P : MvPolynomial (Fin (2 * n - 1)) ℝ} (hP_deg : 2 * P.totalDegree ≤ D) :
    ((liftedIncidencePairsOnZeroLocus (by omega) 𝒞 P \
        liftedIncidencePairs (by omega) (spheresOnZeroLocus (by omega) 𝒞 P)).card : ℝ) ≤
      2 * B * ((spheresNotOnZeroLocus (by omega) 𝒞 P).card : ℝ) := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hsum_le : ∀ σ ∈ spheresNotOnZeroLocus hn1 𝒞 P,
      ((liftedIncidentNeighborsOnZeroLocus hn1 𝒞 P σ).card : ℝ) ≤ B := by
    intro σ hσ
    obtain ⟨hσ_mem, hnot⟩ := (mem_spheresNotOnZeroLocus_iff hn1).mp hσ
    have hσ_pos := hpos σ hσ_mem
    have hΓ := (isAlgebraicSubvarietyOfDegree_clearedLiftPoly hn1 hD hP_deg hσ_pos hσ_mem hnot).2.2
    let Γ : Set (EuclideanSpace ℝ (Fin n)) :=
      (fun x : EuclideanSpace ℝ (Fin n) ↦ (x : Fin n → ℝ)) ⁻¹'
        TauCeti.affineZeroLocus ![spherePoly σ, clearedLiftPoly hn1 σ P]
    have hB_bound := (isNonDegenerate_iff.mp hnd).2 σ hσ_mem Γ hΓ
    let T_set : Set (EuclideanSpace ℝ (Fin n)) :=
      {x ∈ Γ | ∃ σ' ∈ 𝒞, σ' ≠ σ ∧ AreTangentAt σ σ' x}
    have hT_fin : T_set.Finite := (finite_tangencyPoints 𝒞 σ).subset fun _ hx ↦ hx.2
    let T_fin := hT_fin.toFinset
    let F_σ := liftedIncidentNeighborsOnZeroLocus hn1 𝒞 P σ
    have hmap : ∀ B' ∈ F_σ, ∃ z ∈ betaLift hn1 σ ∩ B', eval z P = 0 := fun B' hB' ↦
      ((mem_liftedIncidentNeighborsOnZeroLocus_iff hn1).mp hB').2.2
    let ψ : Set (Fin (2 * n - 1) → ℝ) → EuclideanSpace ℝ (Fin n) := fun B' ↦
      if h : ∃ z ∈ betaLift hn1 σ ∩ B', eval z P = 0 then
        WithLp.toLp 2 (splitX hn1 h.choose)
      else 0
    have hψ_eq : ∀ {B'} (hB' : B' ∈ F_σ), ψ B' = WithLp.toLp 2 (splitX hn1 (hmap B' hB').choose) :=
      fun {B'} hB' ↦ by
        dsimp only [ψ]
        split_ifs with h
        · rfl
        · exact (h (hmap B' hB')).elim
    have hcard_F : F_σ.card ≤ T_fin.card := by
      refine Finset.card_le_card_of_injOn ψ ?_ ?_
      · intro B' hB'; rw [Finset.mem_coe] at hB'
        have hex := hmap B' hB'
        have hB'_mem := (mem_liftedIncidentNeighborsOnZeroLocus_iff hn1).mp hB'
        obtain ⟨σ', hσ', rfl⟩ := (mem_liftedFinset_iff hn1).mp hB'_mem.1
        have hz_inter : hex.choose ∈ betaLift hn1 σ ∩ betaLift hn1 σ' := hex.choose_spec.1
        have htan := areTangentAt_of_mem_betaLift_inter hn1 hσ_pos (hpos σ' hσ') hz_inter
        have hx_cl : eval (fun i ↦ (WithLp.toLp 2 (splitX hn1 hex.choose)) i)
            (clearedLiftPoly hn1 σ P) = 0 := by
          have hev := eval_clearedLiftPoly_of_mem_betaLift hn1 P hz_inter.1
          change eval (splitX hn1 hex.choose) (clearedLiftPoly hn1 σ P) = 0
          rw [hev, hex.choose_spec.2, zero_mul]
        have hx_Γ : WithLp.toLp 2 (splitX hn1 hex.choose) ∈ Γ := by
          rw [Set.mem_preimage, TauCeti.mem_affineZeroLocus]
          intro i; fin_cases i
          · exact (mem_sphere_iff_eval_spherePoly_eq_zero hσ_pos.le).mp
              (areTangentAt_iff.mp htan).1
          · exact hx_cl
        rw [Finset.mem_coe, Set.Finite.mem_toFinset, hψ_eq hB']
        exact ⟨hx_Γ, σ', hσ', fun h_eq ↦ hB'_mem.2.1 (h_eq ▸ rfl), htan⟩
      · intro B₁ hB₁ B₂ hB₂ heq; rw [Finset.mem_coe] at hB₁ hB₂
        have hex₁ := hmap B₁ hB₁; have hex₂ := hmap B₂ hB₂
        have hB₁_mem := (mem_liftedIncidentNeighborsOnZeroLocus_iff hn1).mp hB₁
        have hB₂_mem := (mem_liftedIncidentNeighborsOnZeroLocus_iff hn1).mp hB₂
        obtain ⟨σ₁, hσ₁, rfl⟩ := (mem_liftedFinset_iff hn1).mp hB₁_mem.1
        obtain ⟨σ₂, hσ₂, rfl⟩ := (mem_liftedFinset_iff hn1).mp hB₂_mem.1
        rw [hψ_eq hB₁, hψ_eq hB₂] at heq
        have htan₁ := areTangentAt_of_mem_betaLift_inter hn1 hσ_pos (hpos σ₁ hσ₁)
          hex₁.choose_spec.1
        have htan₂ := areTangentAt_of_mem_betaLift_inter hn1 hσ_pos (hpos σ₂ hσ₂)
          hex₂.choose_spec.1
        have hσeq := eq_of_areTangentAt_of_noThreeMutuallyTangent
          (isNonDegenerate_iff.mp hnd).1 hpos
          hσ_mem hσ₁ hσ₂ (fun h ↦ hB₁_mem.2.1 (h ▸ rfl)) (fun h ↦ hB₂_mem.2.1 (h ▸ rfl))
          htan₁ (heq ▸ htan₂)
        rw [hσeq]
    have hT_card_eq : (T_fin.card : ℝ) = (T_set.ncard : ℝ) := by
      rw [← Set.ncard_coe_finset T_fin]; simp [T_fin, T_set]
    exact (Nat.cast_le.mpr hcard_F).trans (hT_card_eq ▸ hB_bound)
  have h1 := card_I3_le_two_mul_sum hn (𝒞 := 𝒞) (P := P)
  have h2 : ∑ σ ∈ spheresNotOnZeroLocus hn1 𝒞 P,
      ((liftedIncidentNeighborsOnZeroLocus hn1 𝒞 P σ).card : ℝ) ≤
      ∑ _σ ∈ spheresNotOnZeroLocus hn1 𝒞 P, B := Finset.sum_le_sum hsum_le
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  linarith

end OffLocusI3

/-! ### Theorem 2 recall and polynomial partitioning `|I₁|` bounds (Section 3.1) -/

section PartitioningI1

/-- **Theorem 2** (Theorem 0.3 of Guth 2015, ): for any ambient
dimension `d`, equation count bound `m`, and degree bound `e`, there exists `C₁ ≥ 1` such that for
every `k ≤ d`, every finite collection `Γ` of real algebraic varieties in `ℝ^d` of semialgebraic
dimension at most `k` cut out by at most `m` polynomials of degree at most `e`, and every `D ≥ 1`,
there exists a nonzero polynomial `P` of total degree at most `D` whose complement
`{y | eval y P ≠ 0}` has every connected component intersecting at most
`C₁ * Γ.card / D ^ (d - k)` varieties in `Γ`. -/
theorem guth_variety_polynomial_partitioning (d m e : ℕ) :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧
      ∀ (k : ℕ), k ≤ d →
      ∀ (Γ : Finset (Set (Fin d → ℝ))),
        (∀ V ∈ Γ, TauCeti.semialgebraicDim V ≤ (k : WithBot ℕ∞) ∧
          ∃ (r : ℕ) (f : Fin r → MvPolynomial (Fin d) ℝ),
            r ≤ m ∧ (∀ i, (f i).totalDegree ≤ e) ∧ V = TauCeti.affineZeroLocus f) →
        ∀ D : ℕ, 1 ≤ D →
          ∃ P : MvPolynomial (Fin d) ℝ,
            P ≠ 0 ∧ P.totalDegree ≤ D ∧
            ∀ x : Fin d → ℝ, eval x P ≠ 0 →
              (({V ∈ (Γ : Set (Set (Fin d → ℝ))) |
                (V ∩ connectedComponentIn {y | eval y P ≠ 0} x).Nonempty}).ncard : ℝ) ≤
                C₁ * (Γ.card : ℝ) / (D : ℝ) ^ (d - k) :=
  MvPolynomial.guth_variety_polynomial_partitioning d m e

/-- The polynomial-partitioning constant `C₁(2n - 1, n, 2) ≥ 1` provided by Guth's variety
partitioning theorem (`MvPolynomial.guth_variety_polynomial_partitioning_with_component_bound`). -/
noncomputable def guthConst (n : ℕ) : ℝ :=
  (MvPolynomial.guth_variety_polynomial_partitioning_with_component_bound
    (2 * n - 1) n 2).choose

/-- Definitional formula for `Papers.arxiv_2301_06414.guthConst`. -/
theorem guthConst_def (n : ℕ) :
    guthConst n =
      (MvPolynomial.guth_variety_polynomial_partitioning_with_component_bound
        (2 * n - 1) n 2).choose := by
  unfold guthConst; rfl

/-- Positivity lower bound `1 ≤ guthConst n`. -/
theorem one_le_guthConst (n : ℕ) : 1 ≤ guthConst n :=
  (MvPolynomial.guth_variety_polynomial_partitioning_with_component_bound
    (2 * n - 1) n 2).choose_spec.1

private lemma guth_partitioning_liftedFinset {n : ℕ} (hn : 2 ≤ n)
    {𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n)))} (hpos : ∀ σ ∈ 𝒞, 0 < σ.radius)
    {D : ℕ} (hD : 2 ≤ D) :
    ∃ P : MvPolynomial (Fin (2 * n - 1)) ℝ,
      P ≠ 0 ∧ P.totalDegree ≤ D / 2 ∧
      Finite (ConnectedComponents {y : Fin (2 * n - 1) → ℝ | eval y P ≠ 0}) ∧
      Nat.card (ConnectedComponents {y : Fin (2 * n - 1) → ℝ | eval y P ≠ 0}) ≤
        2 * 3 ^ (2 * n - 1) * (D / 2) ^ (2 * n - 1) ∧
      ∀ c : ConnectedComponents {y : Fin (2 * n - 1) → ℝ | eval y P ≠ 0},
        (({V ∈ (liftedFinset (by omega) 𝒞 : Set (Set (Fin (2 * n - 1) → ℝ))) |
            ∃ (y : Fin (2 * n - 1) → ℝ) (hy : eval y P ≠ 0),
              y ∈ V ∧ ConnectedComponents.mk ⟨y, hy⟩ = c}).ncard : ℝ) ≤
          guthConst n * ((liftedFinset (by omega) 𝒞).card : ℝ) / ((D / 2 : ℕ) : ℝ) ^ n := by
  have hn1 : 1 ≤ n := by omega
  have hpart := (MvPolynomial.guth_variety_polynomial_partitioning_with_component_bound
    (2 * n - 1) n 2).choose_spec.2
  have hΓ : ∀ V ∈ liftedFinset hn1 𝒞,
      TauCeti.semialgebraicDim V ≤ ((n - 1 : ℕ) : WithBot ℕ∞) ∧
        ∃ (r : ℕ) (f : Fin r → MvPolynomial (Fin (2 * n - 1)) ℝ),
          r ≤ n ∧ (∀ i, (f i).totalDegree ≤ 2) ∧ V = TauCeti.affineZeroLocus f := fun V hV ↦ by
    obtain ⟨σ, hσ, rfl⟩ := (mem_liftedFinset_iff hn1).mp hV
    rw [betaLift_eq_beta hn1 (hpos σ hσ)]
    exact ⟨(semialgebraicDim_beta hn1 (hpos σ hσ)).le, n, liftPolyFamily hn1 σ, le_rfl,
      totalDegree_liftPolyFamily_le hn1 σ, beta_def hn1 σ⟩
  have h := hpart (n - 1) (by omega) (liftedFinset hn1 𝒞) hΓ (D / 2) (by omega)
  rwa [show (2 * n - 1) - (n - 1) = n by omega] at h

private lemma exists_partitioning_poly_cell_decompose {n D : ℕ} (hn : 2 ≤ n) (hD : 2 ≤ D)
    (hDeven : Even D) {𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n)))}
    (hpos : ∀ σ ∈ 𝒞, 0 < σ.radius)
    (heq : ∀ σ₁ ∈ 𝒞, ∀ σ₂ ∈ 𝒞, σ₁ ≠ σ₂ → ∀ x, AreTangentAt σ₁ σ₂ x →
      x ⟨n - 1, by omega⟩ ≠ σ₁.center ⟨n - 1, by omega⟩ ∧
        x ⟨n - 1, by omega⟩ ≠ σ₂.center ⟨n - 1, by omega⟩) :
    ∃ P : MvPolynomial (Fin (2 * n - 1)) ℝ,
      P ≠ 0 ∧ P.totalDegree ≤ D / 2 ∧
      ∀ (U : ℝ), 0 ≤ U →
        (∀ 𝒞' : Finset (Sphere (EuclideanSpace ℝ (Fin n))),
          𝒞' ⊆ 𝒞 →
          (∀ σ ∈ 𝒞', 0 < σ.radius) →
          (∀ σ₁ ∈ 𝒞', ∀ σ₂ ∈ 𝒞', σ₁ ≠ σ₂ → ∀ x, AreTangentAt σ₁ σ₂ x →
            x ⟨n - 1, by omega⟩ ≠ σ₁.center ⟨n - 1, by omega⟩ ∧
              x ⟨n - 1, by omega⟩ ≠ σ₂.center ⟨n - 1, by omega⟩) →
          (𝒞'.card : ℝ) ≤ guthConst n * 2 ^ n * (𝒞.card : ℝ) / (D : ℝ) ^ n →
          ((liftedIncidencePairs (by omega) 𝒞').card : ℝ) ≤ U) →
        ((liftedIncidencePairs (by omega) 𝒞 \
            liftedIncidencePairsOnZeroLocus (by omega) 𝒞 P).card : ℝ) ≤
          (2 * 3 ^ (2 * n - 1) : ℝ) * ((D / 2 : ℕ) : ℝ) ^ (2 * n - 1) * U := by
  classical
  have hn1 : 1 ≤ n := by omega
  obtain ⟨P, hP_ne, hP_deg, hfin, hcard_cc, hcomp⟩ := guth_partitioning_liftedFinset hn hpos hD
  refine ⟨P, hP_ne, hP_deg, fun U hU hcell_bound ↦ ?_⟩
  let S : Set (Fin (2 * n - 1) → ℝ) := {y | eval y P ≠ 0}
  let _ := Fintype.ofFinite (ConnectedComponents S)
  let I₁ := liftedIncidencePairs hn1 𝒞 \ liftedIncidencePairsOnZeroLocus hn1 𝒞 P
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hI₁_em : I₁ = ∅
  · rw [show (liftedIncidencePairs hn1 𝒞 \
        liftedIncidencePairsOnZeroLocus hn1 𝒞 P) = I₁ from rfl, hI₁_em,
      Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (by positivity) hU
  obtain ⟨p₀, hp₀⟩ := Finset.nonempty_iff_ne_empty.mpr hI₁_em
  have hI₁_ex : ∀ p ∈ I₁, ∃ z ∈ p.1 ∩ p.2, eval z P ≠ 0 := fun p hp ↦ by
    rw [Finset.mem_sdiff, mem_liftedIncidencePairsOnZeroLocus_iff hn1] at hp
    obtain ⟨z, hz⟩ := (mem_liftedIncidencePairs_iff hn1).mp hp.1 |>.2.2.2
    exact ⟨z, hz, fun hev ↦ hp.2 ⟨hp.1, z, hz, hev⟩⟩
  have hex₀ := hI₁_ex p₀ hp₀
  let c₀ : ConnectedComponents S := ConnectedComponents.mk ⟨hex₀.choose, hex₀.choose_spec.2⟩
  let compOf : Set (Fin (2 * n - 1) → ℝ) × Set (Fin (2 * n - 1) → ℝ) →
      ConnectedComponents S := fun p ↦
    if h : ∃ z ∈ p.1 ∩ p.2, eval z P ≠ 0 then
      ConnectedComponents.mk ⟨h.choose, h.choose_spec.2⟩
    else c₀
  have hhalf_eq : ((D / 2 : ℕ) : ℝ) = (D : ℝ) / 2 := by
    obtain ⟨m, hm⟩ := hDeven; rw [show D / 2 = m by omega, hm]; push_cast; ring
  have hper_comp : ∀ c : ConnectedComponents S, ({p ∈ I₁ | compOf p = c}.card : ℝ) ≤ U := by
    intro c
    let 𝒞_c : Finset (Sphere (EuclideanSpace ℝ (Fin n))) :=
      𝒞.filter fun σ ↦ ∃ (y : Fin (2 * n - 1) → ℝ) (hy : eval y P ≠ 0),
        y ∈ betaLift hn1 σ ∧ ConnectedComponents.mk ⟨y, hy⟩ = c
    have h𝒞c_sub : 𝒞_c ⊆ 𝒞 := Finset.filter_subset _ _
    have h𝒞c_pos : ∀ σ ∈ 𝒞_c, 0 < σ.radius := fun σ hσ ↦ hpos σ (h𝒞c_sub hσ)
    have h𝒞c_eq : ∀ σ₁ ∈ 𝒞_c, ∀ σ₂ ∈ 𝒞_c, σ₁ ≠ σ₂ → ∀ x, AreTangentAt σ₁ σ₂ x →
        x ⟨n - 1, by omega⟩ ≠ σ₁.center ⟨n - 1, by omega⟩ ∧
          x ⟨n - 1, by omega⟩ ≠ σ₂.center ⟨n - 1, by omega⟩ :=
      fun σ₁ h₁ σ₂ h₂ ↦ heq σ₁ (h𝒞c_sub h₁) σ₂ (h𝒞c_sub h₂)
    have hfib_sub : {p ∈ I₁ | compOf p = c} ⊆ liftedIncidencePairs hn1 𝒞_c := by
      intro ⟨B₁, B₂⟩ hp
      rw [Finset.mem_filter] at hp
      have hex := hI₁_ex (B₁, B₂) hp.1
      have hp_inc := (mem_liftedIncidencePairs_iff hn1).mp ((Finset.mem_sdiff.mp hp.1).1)
      obtain ⟨σ₁, hσ₁, rfl⟩ := (mem_liftedFinset_iff hn1).mp hp_inc.1
      obtain ⟨σ₂, hσ₂, rfl⟩ := (mem_liftedFinset_iff hn1).mp hp_inc.2.1
      have hcomp_eq : ConnectedComponents.mk ⟨hex.choose, hex.choose_spec.2⟩ = c := by
        have hp2 := hp.2; dsimp only [compOf] at hp2
        split_ifs at hp2 with h
        · exact hp2
        · exact (h hex).elim
      exact (mem_liftedIncidencePairs_iff hn1).mpr
        ⟨(mem_liftedFinset_iff hn1).mpr ⟨σ₁, Finset.mem_filter.mpr
            ⟨hσ₁, hex.choose, hex.choose_spec.2, hex.choose_spec.1.1, hcomp_eq⟩, rfl⟩,
          (mem_liftedFinset_iff hn1).mpr ⟨σ₂, Finset.mem_filter.mpr
            ⟨hσ₂, hex.choose, hex.choose_spec.2, hex.choose_spec.1.2, hcomp_eq⟩, rfl⟩,
          hp_inc.2.2.1, hp_inc.2.2.2⟩
    let V_set : Set (Set (Fin (2 * n - 1) → ℝ)) :=
      {V ∈ (liftedFinset hn1 𝒞 : Set (Set (Fin (2 * n - 1) → ℝ))) |
        ∃ (y : Fin (2 * n - 1) → ℝ) (hy : eval y P ≠ 0),
          y ∈ V ∧ ConnectedComponents.mk ⟨y, hy⟩ = c}
    have hcard_𝒞c_eq : (𝒞_c.card : ℝ) = (V_set.ncard : ℝ) := by
      congr 1; rw [← Set.ncard_coe_finset 𝒞_c]
      refine Set.ncard_congr (fun σ _ ↦ betaLift hn1 σ) ?_ ?_ ?_
      · intro σ hσ; have hσm := Finset.mem_filter.mp (Finset.mem_coe.mp hσ)
        exact ⟨(mem_liftedFinset_iff hn1).mpr ⟨σ, hσm.1, rfl⟩, hσm.2⟩
      · intro σ₁ σ₂ hσ₁ hσ₂ heq_b
        exact betaLift_injective hn (h𝒞c_pos σ₁ (Finset.mem_coe.mp hσ₁))
          (h𝒞c_pos σ₂ (Finset.mem_coe.mp hσ₂)) heq_b
      · intro V hV; obtain ⟨σ, hσ, rfl⟩ := (mem_liftedFinset_iff hn1).mp hV.1
        exact ⟨σ, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hσ, hV.2⟩), rfl⟩
    have hcard_𝒞c_le : (𝒞_c.card : ℝ) ≤ guthConst n * 2 ^ n * (𝒞.card : ℝ) / (D : ℝ) ^ n := by
      rw [hcard_𝒞c_eq]
      have hc_bound := hcomp c
      have hlift_card : ((liftedFinset hn1 𝒞).card : ℝ) = (𝒞.card : ℝ) := by
        exact_mod_cast card_liftedFinset hn hpos
      rw [hlift_card, hhalf_eq,
        show guthConst n * (𝒞.card : ℝ) / ((D : ℝ) / 2) ^ n =
          guthConst n * 2 ^ n * (𝒞.card : ℝ) / (D : ℝ) ^ n by
          rw [div_pow]; field_simp [hD_pos.ne']] at hc_bound
      exact hc_bound
    have hfib_le : ({p ∈ I₁ | compOf p = c}.card : ℝ) ≤
        ((liftedIncidencePairs hn1 𝒞_c).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hfib_sub
    exact hfib_le.trans (hcell_bound 𝒞_c h𝒞c_sub h𝒞c_pos h𝒞c_eq hcard_𝒞c_le)
  have hsum_le : (I₁.card : ℝ) ≤ (Fintype.card (ConnectedComponents S) : ℝ) * U := by
    calc (I₁.card : ℝ) = ∑ c : ConnectedComponents S, ({p ∈ I₁ | compOf p = c}.card : ℝ) := by
          exact_mod_cast Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)
      _ ≤ ∑ _c : ConnectedComponents S, U := Finset.sum_le_sum fun c _ ↦ hper_comp c
      _ = (Fintype.card (ConnectedComponents S) : ℝ) * U := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcc_real : (Fintype.card (ConnectedComponents S) : ℝ) ≤
      (2 * 3 ^ (2 * n - 1) : ℝ) * ((D / 2 : ℕ) : ℝ) ^ (2 * n - 1) := by
    rw [← Nat.card_eq_fintype_card]; exact_mod_cast hcard_cc
  exact hsum_le.trans (mul_le_mul_of_nonneg_right hcc_real hU)

/-- Cellular incidence bound off `Z(P)`: for even `D ≥ 2` and any positive-radius,
`(B, D)`-non-degenerate, equator-avoiding collection `𝒞` of size at most `M`, Guth's variety
partitioning polynomial at degree `D / 2` bounds `|I(𝒞) \ I_{Z(P)}(𝒞)|` in terms of `Theta`. -/
theorem exists_partitioning_poly_I1_bound {n D : ℕ} (hn : 2 ≤ n) (hD : 2 ≤ D) (hDeven : Even D)
    {B M : ℝ} (hM : 0 ≤ M)
    {𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n)))}
    (hpos : ∀ σ ∈ 𝒞, 0 < σ.radius)
    (hnd : IsNonDegenerate 𝒞 B (D : ℝ))
    (heq : ∀ σ₁ ∈ 𝒞, ∀ σ₂ ∈ 𝒞, σ₁ ≠ σ₂ → ∀ x, AreTangentAt σ₁ σ₂ x →
      x ⟨n - 1, by omega⟩ ≠ σ₁.center ⟨n - 1, by omega⟩ ∧
        x ⟨n - 1, by omega⟩ ≠ σ₂.center ⟨n - 1, by omega⟩)
    (hcard : (𝒞.card : ℝ) ≤ M) :
    ∃ P : MvPolynomial (Fin (2 * n - 1)) ℝ,
      P ≠ 0 ∧ P.totalDegree ≤ D / 2 ∧
      ((liftedIncidencePairs (by omega) 𝒞 \
          liftedIncidencePairsOnZeroLocus (by omega) 𝒞 P).card : ℝ) ≤
        (2 * 3 ^ (2 * n - 1) : ℝ) * ((D / 2 : ℕ) : ℝ) ^ (2 * n - 1) *
          Theta n (D : ℝ) B (guthConst n * 2 ^ n * M / (D : ℝ) ^ n) := by
  obtain ⟨P, hP_ne, hP_deg, hcell⟩ :=
    exists_partitioning_poly_cell_decompose hn hD hDeven hpos heq
  have hg_nn : 0 ≤ guthConst n := (zero_lt_one.trans_le (one_le_guthConst n)).le
  have htheta_nn : 0 ≤ Theta n (D : ℝ) B (guthConst n * 2 ^ n * M / (D : ℝ) ^ n) :=
    (theta_nonneg_and_le_sq n (D : ℝ) B (by positivity)).1
  refine ⟨P, hP_ne, hP_deg, hcell _ htheta_nn fun 𝒞' h𝒞'sub h𝒞'pos h𝒞'eq h𝒞'card ↦ ?_⟩
  have h𝒞'M : (𝒞'.card : ℝ) ≤ guthConst n * 2 ^ n * M / (D : ℝ) ^ n :=
    h𝒞'card.trans (by gcongr)
  rw [← card_tangentPairs_eq_card_liftedIncidencePairs hn h𝒞'pos h𝒞'eq]
  exact_mod_cast card_tangentPairs_le_theta h𝒞'pos (hnd.mono_subset h𝒞'sub) h𝒞'M

/-- Single-step cellular incidence bound off `Z(P)` (`Remark 1`): for even `D ≥ 2` and any
positive-radius, equator-avoiding collection `𝒞`, bounding each cell by the trivial quadratic
estimate `|𝒞_c| ^ 2` gives `|I(𝒞) \ I_{Z(P)}(𝒞)| ≤ 2 * 3 ^ (2n - 1) * (D / 2) ^ (2n - 1) *
(guthConst n * 2 ^ n * |𝒞| / D ^ n) ^ 2`. -/
theorem exists_partitioning_poly_I1_trivial_bound {n D : ℕ} (hn : 2 ≤ n) (hD : 2 ≤ D)
    (hDeven : Even D) {𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n)))}
    (hpos : ∀ σ ∈ 𝒞, 0 < σ.radius)
    (heq : ∀ σ₁ ∈ 𝒞, ∀ σ₂ ∈ 𝒞, σ₁ ≠ σ₂ → ∀ x, AreTangentAt σ₁ σ₂ x →
      x ⟨n - 1, by omega⟩ ≠ σ₁.center ⟨n - 1, by omega⟩ ∧
        x ⟨n - 1, by omega⟩ ≠ σ₂.center ⟨n - 1, by omega⟩) :
    ∃ P : MvPolynomial (Fin (2 * n - 1)) ℝ,
      P ≠ 0 ∧ P.totalDegree ≤ D / 2 ∧
      ((liftedIncidencePairs (by omega) 𝒞 \
          liftedIncidencePairsOnZeroLocus (by omega) 𝒞 P).card : ℝ) ≤
        (2 * 3 ^ (2 * n - 1) : ℝ) * ((D / 2 : ℕ) : ℝ) ^ (2 * n - 1) *
          (guthConst n * 2 ^ n * (𝒞.card : ℝ) / (D : ℝ) ^ n) ^ 2 := by
  obtain ⟨P, hP_ne, hP_deg, hcell⟩ :=
    exists_partitioning_poly_cell_decompose hn hD hDeven hpos heq
  refine ⟨P, hP_ne, hP_deg, hcell _ (sq_nonneg _) fun 𝒞' _ h𝒞'pos _ h𝒞'card ↦ ?_⟩
  have hsub : liftedIncidencePairs (by omega) 𝒞' ⊆
      liftedFinset (by omega) 𝒞' ×ˢ liftedFinset (by omega) 𝒞' := fun p hp ↦
    Finset.mem_product.mpr ⟨(mem_liftedIncidencePairs_iff (by omega)).mp hp |>.1,
      (mem_liftedIncidencePairs_iff (by omega)).mp hp |>.2.1⟩
  have hnat : (liftedIncidencePairs (by omega) 𝒞').card ≤ 𝒞'.card ^ 2 := by
    have h1 := (Finset.card_le_card hsub).trans (by rw [Finset.card_product, ← sq])
    rwa [card_liftedFinset hn h𝒞'pos] at h1
  have hreal : ((liftedIncidencePairs (by omega) 𝒞').card : ℝ) ≤ (𝒞'.card : ℝ) ^ 2 := by
    exact_mod_cast hnat
  exact hreal.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) h𝒞'card 2)

end PartitioningI1

/-! ### Algebraic contribution `|I₄|` bound via vertical derivatives (Section 3.2) -/

section AlgebraicContributionI4

/-- One-step incidence difference bound: when every incidence in `𝒟` lies in `Z(P)` and
`2 * P.totalDegree ≤ D`, `|I(𝒟) \ I(𝒟_{Z(P)})| ≤ 2 * B * |𝒟 \ 𝒟_{Z(P)}|`. -/
theorem card_sdiff_spheresOnZeroLocus_le {n D : ℕ} (hn : 2 ≤ n) (hD : 1 ≤ D) {B : ℝ}
    {𝒟 : Finset (Sphere (EuclideanSpace ℝ (Fin n)))}
    (hpos : ∀ σ ∈ 𝒟, 0 < σ.radius) (hnd : IsNonDegenerate 𝒟 B (D : ℝ))
    {P : MvPolynomial (Fin (2 * n - 1)) ℝ} (hP_deg : 2 * P.totalDegree ≤ D)
    (hsub_loc : liftedIncidencePairs (by omega) 𝒟 =
      liftedIncidencePairsOnZeroLocus (by omega) 𝒟 P) :
    ((liftedIncidencePairs (by omega) 𝒟 \
        liftedIncidencePairs (by omega) (spheresOnZeroLocus (by omega) 𝒟 P)).card : ℝ) ≤
      2 * B * ((spheresNotOnZeroLocus (by omega) 𝒟 P).card : ℝ) := by
  rw [hsub_loc]; exact card_I3_le hn hD hpos hnd hP_deg

private lemma rename_xIdx_eq_of_pderiv_yIdx_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {P : MvPolynomial (Fin (2 * n - 1)) ℝ}
    (hpd : ∀ j : Fin (n - 1), pderiv (yIdx hn j) P = 0) :
    let g : Fin (2 * n - 1) → Fin n := fun k ↦ if h : k.1 < n then ⟨k.1, h⟩ else ⟨0, hn⟩
    rename (xIdx hn) (rename g P) = P := by
  intro g
  have hy_zero : ∀ s ∈ P.support, ∀ j : Fin (n - 1), s (yIdx hn j) = 0 := by
    intro s hs j; by_contra hne
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hne
    let s' : Fin (2 * n - 1) →₀ ℕ := s - Finsupp.single (yIdx hn j) 1
    have hs'_add : s' + Finsupp.single (yIdx hn j) 1 = s := by
      ext k; by_cases hk : k = yIdx hn j <;> simp [s', hk, hm]
    have hc : (pderiv (yIdx hn j) P).coeff s' = 0 := by rw [hpd j]; simp
    rw [coeff_pderiv, hs'_add] at hc
    exact (mul_ne_zero (mem_support_iff.mp hs) (by positivity : ((s' (yIdx hn j) : ℝ) + 1) ≠ 0)) hc
  conv_rhs => rw [P.as_sum]
  conv_lhs => rw [P.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [rename_monomial, rename_monomial]
  have hfix : ∀ a ∈ s.support, (xIdx hn ∘ g) a = id a := fun a ha ↦ by
    have hlt : a.1 < n := by
      by_contra hge
      let j : Fin (n - 1) := ⟨a.1 - n, by omega⟩
      exact (Finsupp.mem_support_iff.mp ha)
        ((Fin.ext (by simp [j]; omega) : yIdx hn j = a) ▸ hy_zero s hs j)
    exact Fin.ext (by simp [g, hlt])
  rw [← Finsupp.mapDomain_comp, Finsupp.mapDomain_congr hfix, Finsupp.mapDomain_id]

private lemma card_liftedIncidencePairs_spheresOnZeroLocus_le_aux (n D : ℕ) (hn : 2 ≤ n)
    (hD : 1 ≤ D) {B : ℝ} (hB : 0 ≤ B) :
    ∀ d : ℕ, ∀ (𝒟 : Finset (Sphere (EuclideanSpace ℝ (Fin n))))
      (P : MvPolynomial (Fin (2 * n - 1)) ℝ),
      (∀ σ ∈ 𝒟, 0 < σ.radius) → IsNonDegenerate 𝒟 B (D : ℝ) →
      P ≠ 0 → P.totalDegree = d → 2 * P.totalDegree ≤ D →
      ((liftedIncidencePairs (by omega) (spheresOnZeroLocus (by omega) 𝒟 P)).card : ℝ) ≤
        2 * B * ((spheresOnZeroLocus (by omega) 𝒟 P).card : ℝ) + (D : ℝ) ^ 2 := by
  classical
  have hn1 : 1 ≤ n := by omega
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro 𝒟 P hpos hnd hP_ne hP_eq hP_deg
    let 𝒟₁ := spheresOnZeroLocus hn1 𝒟 P
    have h𝒟₁_sub : 𝒟₁ ⊆ 𝒟 := spheresOnZeroLocus_subset hn1 𝒟 P
    have h𝒟₁_pos : ∀ σ ∈ 𝒟₁, 0 < σ.radius := fun σ hσ ↦ hpos σ (h𝒟₁_sub hσ)
    have h𝒟₁_nd : IsNonDegenerate 𝒟₁ B (D : ℝ) := hnd.mono_subset h𝒟₁_sub
    by_cases hpd : ∃ j : Fin (n - 1), pderiv (yIdx hn1 j) P ≠ 0
    · obtain ⟨j, hj⟩ := hpd
      let P' := pderiv (yIdx hn1 j) P
      have hP'_lt : P'.totalDegree < P.totalDegree := totalDegree_pderiv_lt hj
      have hP'_deg : 2 * P'.totalDegree ≤ D := by omega
      have hsub_loc : liftedIncidencePairs hn1 𝒟₁ =
          liftedIncidencePairsOnZeroLocus hn1 𝒟₁ P' := by
        refine Finset.Subset.antisymm ?_ (liftedIncidencePairsOnZeroLocus_subset hn1 𝒟₁ P')
        intro ⟨B₁, B₂⟩ hp
        have hp_mem := (mem_liftedIncidencePairs_iff hn1).mp hp
        obtain ⟨σ₁, hσ₁, rfl⟩ := (mem_liftedFinset_iff hn1).mp hp_mem.1
        obtain ⟨σ₂, hσ₂, rfl⟩ := (mem_liftedFinset_iff hn1).mp hp_mem.2.1
        obtain ⟨z, hz⟩ := hp_mem.2.2.2
        have h₁ := h𝒟₁_pos σ₁ hσ₁; have h₂ := h𝒟₁_pos σ₂ hσ₂
        have hev := eval_pderiv_yIdx_eq_zero_of_beta_subset_zeroLocus hn1
          (fun h ↦ hp_mem.2.2.1 (congrArg (betaLift hn1) h)) h₁ h₂
          (by rw [← betaLift_eq_beta hn1 h₁]; exact ((mem_spheresOnZeroLocus_iff hn1).mp hσ₁).2)
          (by rw [← betaLift_eq_beta hn1 h₂]; exact ((mem_spheresOnZeroLocus_iff hn1).mp hσ₂).2)
          (by rw [← betaLift_eq_beta hn1 h₁, ← betaLift_eq_beta hn1 h₂]; exact hz) j
        exact (mem_liftedIncidencePairsOnZeroLocus_iff hn1).mpr ⟨hp, z, hz, hev⟩
      let 𝒟₂ := spheresOnZeroLocus hn1 𝒟₁ P'
      have hsplit_r : ((liftedIncidencePairs hn1 𝒟₁).card : ℝ) =
          ((liftedIncidencePairs hn1 𝒟₁ \ liftedIncidencePairs hn1 𝒟₂).card : ℝ) +
            ((liftedIncidencePairs hn1 𝒟₂).card : ℝ) := by
        exact_mod_cast (Finset.card_sdiff_add_card_eq_card
          (liftedIncidencePairs_mono hn1 (spheresOnZeroLocus_subset hn1 𝒟₁ P'))).symm
      have hdiff_le := card_sdiff_spheresOnZeroLocus_le hn hD h𝒟₁_pos h𝒟₁_nd hP'_deg hsub_loc
      have hih := ih P'.totalDegree (hP_eq ▸ hP'_lt) 𝒟₁ P' h𝒟₁_pos h𝒟₁_nd hj rfl hP'_deg
      have hsum_card : ((spheresNotOnZeroLocus hn1 𝒟₁ P').card : ℝ) + (𝒟₂.card : ℝ) =
          (𝒟₁.card : ℝ) := by
        exact_mod_cast card_spheresNotOnZeroLocus_add_card_spheresOnZeroLocus hn1 𝒟₁ P'
      dsimp only [𝒟₂] at hsplit_r hsum_card
      calc
        ((liftedIncidencePairs hn1 𝒟₁).card : ℝ)
            = ((liftedIncidencePairs hn1 𝒟₁ \ liftedIncidencePairs hn1 𝒟₂).card : ℝ) +
                ((liftedIncidencePairs hn1 𝒟₂).card : ℝ) := hsplit_r
        _ ≤ 2 * B * ((spheresNotOnZeroLocus hn1 𝒟₁ P').card : ℝ) +
              (2 * B * ((spheresOnZeroLocus hn1 𝒟₁ P').card : ℝ) + (D : ℝ) ^ 2) :=
            add_le_add hdiff_le hih
        _ = 2 * B * (((spheresNotOnZeroLocus hn1 𝒟₁ P').card : ℝ) +
              ((spheresOnZeroLocus hn1 𝒟₁ P').card : ℝ)) + (D : ℝ) ^ 2 := by ring
        _ = 2 * B * (𝒟₁.card : ℝ) + (D : ℝ) ^ 2 := by rw [hsum_card]
    · push Not at hpd
      let g : Fin (2 * n - 1) → Fin n := fun k ↦ if h : k.1 < n then ⟨k.1, h⟩ else ⟨0, hn1⟩
      let R : MvPolynomial (Fin n) ℝ := rename g P
      have hren : rename (xIdx hn1) R = P := rename_xIdx_eq_of_pderiv_yIdx_eq_zero hn1 hpd
      have hR_nz : R ≠ 0 := fun h0 ↦ hP_ne (by rw [← hren, h0, map_zero])
      have hR_deg : R.totalDegree ≤ P.totalDegree := totalDegree_rename_le g P
      have hvan_all : ∀ σ ∈ 𝒟₁, ∀ x ∈ σ, eval (fun i ↦ x i) R = 0 := by
        intro σ hσ
        have hσ_pos := h𝒟₁_pos σ hσ
        let lin : MvPolynomial (Fin n) ℝ :=
          X ⟨n - 1, by omega⟩ - C (σ.center ⟨n - 1, by omega⟩)
        have hvan_mul : ∀ x ∈ σ, eval (fun i ↦ x i) (R * lin) = 0 := fun x hx ↦ by
          rw [map_mul]
          by_cases hlast : x ⟨n - 1, by omega⟩ = σ.center ⟨n - 1, by omega⟩
          · simp [lin, hlast]
          · let z := joinXY hn1 (fun i ↦ x i) fun j ↦
              (x ⟨j.1, by omega⟩ - σ.center ⟨j.1, by omega⟩) /
                (x ⟨n - 1, by omega⟩ - σ.center ⟨n - 1, by omega⟩)
            have hz : z ∈ betaLift hn1 σ := by
              rw [mem_betaLift_iff hn1 hσ_pos]
              refine ⟨by simpa [z] using hx, by simpa [z] using hlast, fun j ↦ by simp [z]⟩
            have hevP : eval z P = 0 := ((mem_spheresOnZeroLocus_iff hn1).mp hσ).2 hz
            rw [← hren, eval_rename, show z ∘ xIdx hn1 = fun i ↦ x i from funext fun i ↦ by
              simp [z]] at hevP
            rw [hevP, zero_mul]
        have hdivR : spherePoly σ ∣ R := by
          have hdvd := spherePoly_dvd_of_subset_zeroLocus hn hσ_pos hvan_mul
          have hprime := UniqueFactorizationMonoid.irreducible_iff_prime.mp
            (irreducible_spherePoly hn hσ_pos)
          rcases hprime.dvd_or_dvd hdvd with h | ⟨q, hq⟩
          · exact h
          · have hlin_nz : lin ≠ 0 := fun h0 ↦ by
              have hev := congrArg (eval fun _ ↦ σ.center ⟨n - 1, by omega⟩ + 1) h0
              simp [lin] at hev
            have hdeg := totalDegree_mul_of_isDomain (spherePoly_ne_zero hn1 σ)
              (right_ne_zero_of_mul (hq ▸ hlin_nz))
            rw [← hq, totalDegree_spherePoly hn1 σ] at hdeg
            have hdeg_lin : lin.totalDegree ≤ 1 :=
              (totalDegree_sub _ _).trans
                (max_le (by rw [totalDegree_X]) (by rw [totalDegree_C]; omega))
            omega
        obtain ⟨q, hq⟩ := hdivR
        intro x hx; rw [hq, map_mul, (mem_sphere_iff_eval_spherePoly_eq_zero hσ_pos.le).mp hx,
          zero_mul]
      have hcard_le_D : 𝒟₁.card ≤ D := by
        have h := two_mul_card_le_totalDegree_of_forall_subset hn h𝒟₁_pos hR_nz hvan_all; omega
      have hinc_le : (liftedIncidencePairs hn1 𝒟₁).card ≤ D ^ 2 := by
        have h1 : liftedIncidencePairs hn1 𝒟₁ ⊆ liftedFinset hn1 𝒟₁ ×ˢ liftedFinset hn1 𝒟₁ :=
          fun p hp ↦ Finset.mem_product.mpr ⟨(mem_liftedIncidencePairs_iff hn1).mp hp |>.1,
            (mem_liftedIncidencePairs_iff hn1).mp hp |>.2.1⟩
        have h2 := (Finset.card_le_card h1).trans (by rw [Finset.card_product, ← sq])
        rw [card_liftedFinset hn h𝒟₁_pos] at h2
        exact h2.trans (Nat.pow_le_pow_left hcard_le_D 2)
      have hinc_r : ((liftedIncidencePairs hn1 𝒟₁).card : ℝ) ≤ (D : ℝ) ^ 2 := by
        exact_mod_cast hinc_le
      linarith [show 0 ≤ 2 * B * (𝒟₁.card : ℝ) by positivity]

/-- Algebraic zero-locus incidence bound: for any nonzero polynomial `P` with
`2 * P.totalDegree ≤ D`, `|I(𝒟_{Z(P)})| ≤ 2 * B * |𝒟_{Z(P)}| + D ^ 2`. -/
theorem card_liftedIncidencePairs_spheresOnZeroLocus_le {n D : ℕ} (hn : 2 ≤ n) (hD : 1 ≤ D)
    {B : ℝ} (hB : 0 ≤ B)
    {𝒟 : Finset (Sphere (EuclideanSpace ℝ (Fin n)))}
    (hpos : ∀ σ ∈ 𝒟, 0 < σ.radius) (hnd : IsNonDegenerate 𝒟 B (D : ℝ))
    {P : MvPolynomial (Fin (2 * n - 1)) ℝ} (hP_ne : P ≠ 0) (hP_deg : 2 * P.totalDegree ≤ D) :
    ((liftedIncidencePairs (by omega) (spheresOnZeroLocus (by omega) 𝒟 P)).card : ℝ) ≤
      2 * B * ((spheresOnZeroLocus (by omega) 𝒟 P).card : ℝ) + (D : ℝ) ^ 2 :=
  card_liftedIncidencePairs_spheresOnZeroLocus_le_aux n D hn hD hB P.totalDegree 𝒟 P
    hpos hnd hP_ne rfl hP_deg

end AlgebraicContributionI4

end Papers.arxiv_2301_06414

end
