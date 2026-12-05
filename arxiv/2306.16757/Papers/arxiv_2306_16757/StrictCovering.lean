module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Bär, Jasper Nalbach, Erika Ábrahám,
   Christopher W. Brown, "Exploiting Strict Constraints in the Cylindrical Algebraic Covering",
   arXiv:2306.16757, https://arxiv.org/abs/2306.16757. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16757.Decomposition
public import TauCeti.Geometry.RealAlgebraic.Projection.Collins
public import TauCeti.Geometry.RealAlgebraic.Stack.Delineation
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Algebra.MvPolynomial.Equiv
import TauCeti.Geometry.RealAlgebraic.Projection.Delineability

/-!
# Exploiting Strict Constraints in Cylindrical Algebraic Covering (Section 3)

This module formalizes Section 3 (`sec:main`, `main.tex:499-606`) of Bär, Nalbach, Ábrahám, and
Brown, *Exploiting Strict Constraints in the Cylindrical Algebraic Covering* (`arXiv:2306.16757`):

* **Theorem 2** (`thm:intervals`, `main.tex:560-568`): if closed sets `S₁, …, Sₖ ⊆ ℝⁱ` cover the
  cylinder `S × ℝ` over `S ⊆ ℝⁱ⁻¹`, then they also cover `cl(S) × ℝ`
  (`closure_cylinderSet_subset_iUnion_of_isClosed`);
* **Remark after Theorem 2** (`main.tex:571`, Figure 2c): a closed semialgebraic cell in `ℝ²`
  whose projection to `ℝ¹` is open and not closed
  (`exists_isClosed_isCell_not_isClosed_projectStep`);
* **Concrete covering projection operator (`collinsCoveringProj`)**: constructed from
  `Finset.collinsProjection` (`TauCeti.Geometry.RealAlgebraic.Projection.Collins`) over `ℚ`,
  proved to satisfy Definition 3 (`isCoveringProjOperator_collinsCoveringProj`), Theorem 1
  (`calc_unsat`), and boundary-addition invariance (`collinsCoveringProj_extend_eq`);
* **Theorem 3** (`thm:calc-ext`, `main.tex:575-593`): proved for any delineating projection
  operator (`calc_ext_unsat_of_isDelineatingProjOperator`) and instantiated unconditionally for
  `collinsCoveringProj` (`calc_ext_unsat`), together with the Boolean closed-flag propagation rule
  (`isUnsat_flaggedCell_propagation`, `main.tex:597`);
* **Formalization-note witnesses**:
  1. `exists_isCoveringProjOperator_not_calc_ext`: Definition 3 alone, without specifying a
     delineating projection operator, does not force Theorem 3;
  2. `exists_boundary_cell_not_subset_closure`: an explicit polynomial in `ℚ[x₁, x₂]` refuting
     the proof-sketch subclaim (`main.tex:584`) that `(s, s') ∈ bound(S(P, (s, s₀)))` implies
     `S(P, (s, s')) ⊆ cl(S(P, (s, s₀)))`.
-/

public section

open Set Topology MvPolynomial

namespace Papers.arxiv_2306_16757

/-! ### Theorem 2 (`thm:intervals`, `main.tex:560-568`) and Figure 2c remark -/

/-- **Theorem 2 (`thm:intervals`, `main.tex:560-568`).**
Assume `i = m + 1 ≥ 1`, closed sets `T 0, …, T (k - 1) ⊆ ℝⁱ`, and `S ⊆ ℝᵐ` such that
`S × ℝ ⊆ ⋃ j, T j`. Then `cl(S) × ℝ ⊆ ⋃ j, T j`.

This strictly generalizes the paper's statement by dropping the unused cell (connectedness and
nonemptiness) and `k > 0` hypotheses. -/
theorem closure_cylinderSet_subset_iUnion_of_isClosed {m k : ℕ}
    {T : Fin k → Set (Fin (m + 1) → ℝ)} {S : Set (Fin m → ℝ)}
    (hT : ∀ j, IsClosed (T j))
    (hcov : cylinderSet S ⊆ ⋃ j, T j) :
    cylinderSet (closure S) ⊆ ⋃ j, T j := by
  rw [← closure_cylinderSet]
  exact closure_minimal hcov (isClosed_iUnion_of_finite hT)

/-- **Remark after Theorem 2 (`main.tex:571`, Figure 2c).**
The projection of a closed semialgebraic cell need not be closed: the hyperbola branch
`{(x₁, x₂) ∈ ℝ² | x₁ > 0 ∧ x₁ · x₂ = 1}` is a closed semialgebraic cell whose projection to `ℝ¹`
is `(0, ∞)`, which is not closed. -/
theorem exists_isClosed_isCell_not_isClosed_projectStep :
    ∃ S : Set (Fin 2 → ℝ),
      IsClosed S ∧ IsCell S ∧ TauCeti.IsSemialgebraic S ∧ ¬ IsClosed (projectStep S) := by
  let S : Set (Fin 2 → ℝ) := {z | 0 < z 0 ∧ z 0 * z 1 = 1}
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · have hEq : S = {z : Fin 2 → ℝ | 0 ≤ z 0} ∩ {z : Fin 2 → ℝ | z 0 * z 1 = 1} := by
      ext z
      simp only [S, mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨hpos, hmul⟩
        exact ⟨le_of_lt hpos, hmul⟩
      · rintro ⟨hnn, hmul⟩
        refine ⟨lt_of_le_of_ne hnn ?_, hmul⟩
        intro h0
        rw [← h0, zero_mul] at hmul
        exact zero_ne_one hmul
    rw [hEq]
    exact (isClosed_le continuous_const (continuous_apply 0)).inter
      (isClosed_eq ((continuous_apply 0).mul (continuous_apply 1)) continuous_const)
  · have himg : S = (fun t : ℝ ↦ ![t, t⁻¹]) '' Ioi (0 : ℝ) := by
      ext z
      simp only [S, mem_ofPred_eq, mem_image, mem_Ioi]
      constructor
      · rintro ⟨hpos, hmul⟩
        refine ⟨z 0, hpos, ?_⟩
        funext k
        fin_cases k
        · rfl
        · exact (eq_inv_of_mul_eq_one_right hmul).symm
      · rintro ⟨t, ht, rfl⟩
        exact ⟨ht, mul_inv_cancel₀ (ne_of_gt ht)⟩
    rw [himg]
    have hcont : ContinuousOn (fun t : ℝ ↦ (![t, t⁻¹] : Fin 2 → ℝ)) (Ioi 0) := by
      refine continuousOn_pi.2 fun k ↦ ?_
      fin_cases k
      · exact continuousOn_id
      · exact continuousOn_inv₀.mono fun t ht ↦ ne_of_gt ht
    exact isCell_of_isConnected (isConnected_Ioi.image _ hcont)
  · have hEq : S = {z : Fin 2 → ℝ | 0 < eval z (X 0)} ∩
        {z : Fin 2 → ℝ | eval z (X 0 * X 1 - 1) = 0} := by
      ext z
      simp only [S, mem_inter_iff, mem_ofPred_eq, eval_X, map_sub, map_mul, map_one, sub_eq_zero]
    rw [hEq]
    exact (TauCeti.isSemialgebraic_eval_pos (X 0)).inter
      (TauCeti.isSemialgebraic_eval_eq_zero (X 0 * X 1 - 1))
  · have hproj : projectStep S = {y : Fin 1 → ℝ | 0 < y 0} := by
      ext y
      simp only [mem_projectStep, S, mem_ofPred_eq]
      constructor
      · rintro ⟨z, ⟨hpos, _⟩, rfl⟩
        exact hpos
      · intro hy
        refine ⟨![y 0, (y 0)⁻¹], ⟨hy, mul_inv_cancel₀ (ne_of_gt hy)⟩, ?_⟩
        funext k
        fin_cases k
        rfl
    rw [hproj]
    intro hcl
    have hlim : Filter.Tendsto (fun n : ℕ ↦ (fun _ : Fin 1 ↦ (1 : ℝ) / ((n : ℝ) + 1)))
        Filter.atTop (𝓝 (fun _ : Fin 1 ↦ (0 : ℝ))) := by
      rw [tendsto_pi_nhds]
      intro _
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    have hmem : ∀ n : ℕ,
        (fun _ : Fin 1 ↦ (1 : ℝ) / ((n : ℝ) + 1)) ∈ {y : Fin 1 → ℝ | 0 < y 0} :=
      fun n ↦ show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity
    have h0 : (fun _ : Fin 1 ↦ (0 : ℝ)) ∈ {y : Fin 1 → ℝ | 0 < y 0} :=
      hcl.mem_of_tendsto hlim (Filter.Eventually.of_forall hmem)
    exact lt_irrefl (0 : ℝ) h0

/-! ### Delineability-based covering projection and Collins projection -/

/-- The univariate polynomial family obtained from a finite set `F ⊆ ℚ[x₁, …, x_{m+1}]` by
singling out the last variable `x_{m+1}` via `MvPolynomial.finSuccEquiv' ℚ (Fin.last m)`. -/
noncomputable def lastVarFamily {m : ℕ} (F : Finset (MvPolynomial (Fin (m + 1)) ℚ)) :
    Finset (Polynomial (MvPolynomial (Fin m) ℚ)) := by
  classical
  exact F.image (MvPolynomial.finSuccEquiv' ℚ (Fin.last m))

/-- The Collins projection of a finite rational polynomial family `F ⊆ ℚ[x₁, …, x_{m+1}]`,
eliminating the last variable `x_{m+1}` via `Finset.collinsProjection`. -/
noncomputable def collinsProj {m : ℕ} (F : Finset (MvPolynomial (Fin (m + 1)) ℚ)) :
    Finset (MvPolynomial (Fin m) ℚ) :=
  (lastVarFamily F).collinsProjection

/-- Concrete covering projection operator induced by Collins projection on the union
`⋃ j, P j`. -/
noncomputable def collinsCoveringProj {m k : ℕ}
    (P : Fin k → Finset (MvPolynomial (Fin (m + 1)) ℚ)) :
    Finset (MvPolynomial (Fin m) ℚ) := by
  classical
  exact collinsProj (Finset.univ.biUnion P)

/-- **Delineability property of a covering projection operator.**
An operator `proj` is *delineating* if for every `P₁, …, Pₖ ⊆ ℚ[x₁, …, x_{m+1}]`, `s ∈ ℝᵐ`,
and `s'₁, …, s'ₖ ∈ ℝ`, the union `F = ⋃ j, P j` admits a `TauCeti.Delineation` over the base
cell `S(proj(P, s, s'), s)`. -/
def IsDelineatingProjOperator
    (proj : ∀ {m k : ℕ}, (Fin k → Finset (MvPolynomial (Fin (m + 1)) ℚ)) →
      (Fin m → ℝ) → (Fin k → ℝ) → Finset (MvPolynomial (Fin m) ℚ)) : Prop :=
  ∀ {m k : ℕ} (P : Fin k → Finset (MvPolynomial (Fin (m + 1)) ℚ))
    (s : Fin m → ℝ) (s' : Fin k → ℝ),
    let C := maxSignInvariantCell (proj P s s' : Set _) s
    let F := by classical exact Finset.univ.biUnion P
    Nonempty (TauCeti.Delineation fun (p : lastVarFamily F) (x : C) ↦
      p.1.map (MvPolynomial.eval₂Hom (Rat.castHom ℝ) x.1))

/-- Ambient cylinder embedding `C × ℝ → ℝᵐ⁺¹` adjoining the last coordinate via `Fin.snoc`. -/
private def snocCyl {m : ℕ} (C : Set (Fin m → ℝ)) (z : C × ℝ) : Fin (m + 1) → ℝ :=
  Fin.snoc (α := fun _ ↦ ℝ) z.1.1 z.2

private theorem continuous_snocCyl {m : ℕ} (C : Set (Fin m → ℝ)) : Continuous (snocCyl C) :=
  continuous_finSnoc.comp (continuous_subtype_val.prodMap continuous_id)

private theorem insertNth_last_eq_snoc {m : ℕ} (s : Fin m → ℝ) (t : ℝ) :
    Fin.insertNth (α := fun _ ↦ ℝ) (Fin.last m) t s = Fin.snoc (α := fun _ ↦ ℝ) s t := by
  funext k
  refine Fin.lastCases ?_ (fun j ↦ ?_) k
  · simp only [Fin.insertNth_apply_same, Fin.snoc_last]
  · rw [Fin.snoc_castSucc, ← Fin.succAbove_last, Fin.insertNth_apply_succAbove]

private theorem eval_lastVar_eq_evalRat {m : ℕ} (f : MvPolynomial (Fin (m + 1)) ℚ)
    (x : Fin m → ℝ) (t : ℝ) :
    ((MvPolynomial.finSuccEquiv' ℚ (Fin.last m) f).map
      (MvPolynomial.eval₂Hom (Rat.castHom ℝ) x)).eval t =
      evalRat (Fin.snoc (α := fun _ ↦ ℝ) x t) f := by
  rw [MvPolynomial.polynomial_eval_map_finSuccEquiv', insertNth_last_eq_snoc, evalRat_eq_eval₂]

private theorem mem_lastVarFamily {m : ℕ} {F : Finset (MvPolynomial (Fin (m + 1)) ℚ)}
    {f : MvPolynomial (Fin (m + 1)) ℚ} (hf : f ∈ F) :
    MvPolynomial.finSuccEquiv' ℚ (Fin.last m) f ∈ lastVarFamily F := by
  classical
  exact Finset.mem_image_of_mem _ hf

private theorem isSignInvariantFor_image_sectionSet {m : ℕ}
    {F : Finset (MvPolynomial (Fin (m + 1)) ℚ)} {C : Set (Fin m → ℝ)}
    (D : TauCeti.Delineation fun (p : lastVarFamily F) (x : C) ↦
      p.1.map (MvPolynomial.eval₂Hom (Rat.castHom ℝ) x.1))
    (r : Fin D.count) :
    IsSignInvariantFor (F : Set _) (snocCyl C '' TauCeti.sectionSet D.root r) := by
  rw [isSignInvariantFor_iff]
  intro f hf
  rw [TauCeti.signInvariant_image]
  have hfn : (fun y ↦ evalRat y f) ∘ snocCyl C =
      fun z : C × ℝ ↦ ((MvPolynomial.finSuccEquiv' ℚ (Fin.last m) f).map
        (MvPolynomial.eval₂Hom (Rat.castHom ℝ) z.1.1)).eval z.2 := by
    funext z
    exact (eval_lastVar_eq_evalRat f z.1.1 z.2).symm
  rw [hfn]
  exact D.signInvariant_sectionSet ⟨_, mem_lastVarFamily hf⟩ r

private theorem isSignInvariantFor_image_sectorSet {m : ℕ}
    {F : Finset (MvPolynomial (Fin (m + 1)) ℚ)} {C : Set (Fin m → ℝ)}
    (D : TauCeti.Delineation fun (p : lastVarFamily F) (x : C) ↦
      p.1.map (MvPolynomial.eval₂Hom (Rat.castHom ℝ) x.1))
    (q : Fin (D.count + 1)) :
    IsSignInvariantFor (F : Set _) (snocCyl C '' TauCeti.sectorSet D.root q) := by
  rw [isSignInvariantFor_iff]
  intro f hf
  rw [TauCeti.signInvariant_image]
  have hfn : (fun y ↦ evalRat y f) ∘ snocCyl C =
      fun z : C × ℝ ↦ ((MvPolynomial.finSuccEquiv' ℚ (Fin.last m) f).map
        (MvPolynomial.eval₂Hom (Rat.castHom ℝ) z.1.1)).eval z.2 := by
    funext z
    exact (eval_lastVar_eq_evalRat f z.1.1 z.2).symm
  rw [hfn]
  exact D.signInvariant_sectorSet ⟨_, mem_lastVarFamily hf⟩ q

private theorem isCell_image_sectionSet {m : ℕ}
    {F : Finset (MvPolynomial (Fin (m + 1)) ℚ)} {C : Set (Fin m → ℝ)} (hC : IsCell C)
    (D : TauCeti.Delineation fun (p : lastVarFamily F) (x : C) ↦
      p.1.map (MvPolynomial.eval₂Hom (Rat.castHom ℝ) x.1))
    (r : Fin D.count) :
    IsCell (snocCyl C '' TauCeti.sectionSet D.root r) := by
  have := isConnected_iff_connectedSpace.1 hC.isConnected
  exact isCell_of_isConnected
    ((TauCeti.isConnected_sectionSet (D.continuous_root r)).image _
      (continuous_snocCyl C).continuousOn)

private theorem isCell_image_sectorSet {m : ℕ}
    {F : Finset (MvPolynomial (Fin (m + 1)) ℚ)} {C : Set (Fin m → ℝ)} (hC : IsCell C)
    (D : TauCeti.Delineation fun (p : lastVarFamily F) (x : C) ↦
      p.1.map (MvPolynomial.eval₂Hom (Rat.castHom ℝ) x.1))
    (q : Fin (D.count + 1)) :
    IsCell (snocCyl C '' TauCeti.sectorSet D.root q) := by
  have := isConnected_iff_connectedSpace.1 hC.isConnected
  exact isCell_of_isConnected
    ((TauCeti.isConnected_sectorSet D.continuous_root D.strictMono_root q).image _
      (continuous_snocCyl C).continuousOn)

private theorem evalRat_eq_zero_of_sector_zero {m : ℕ}
    {F : Finset (MvPolynomial (Fin (m + 1)) ℚ)} {C : Set (Fin m → ℝ)}
    (D : TauCeti.Delineation fun (p : lastVarFamily F) (x : C) ↦
      p.1.map (MvPolynomial.eval₂Hom (Rat.castHom ℝ) x.1))
    {q : Fin (D.count + 1)} {x : C} {t : ℝ}
    (hsec : (x, t) ∈ TauCeti.sectorSet D.root q)
    {f : MvPolynomial (Fin (m + 1)) ℚ} (hf : f ∈ F)
    (h0 : evalRat (Fin.snoc (α := fun _ ↦ ℝ) x.1 t) f = 0) (y : ℝ) :
    evalRat (Fin.snoc (α := fun _ ↦ ℝ) x.1 y) f = 0 := by
  set p := (MvPolynomial.finSuccEquiv' ℚ (Fin.last m) f).map
    (MvPolynomial.eval₂Hom (Rat.castHom ℝ) x.1)
  have hpt : p.IsRoot t := by
    rw [Polynomial.IsRoot, eval_lastVar_eq_evalRat]
    exact h0
  have hp0 : p = 0 := by
    by_contra hpne
    obtain ⟨r, hr⟩ := D.exists_root_eq ⟨_, mem_lastVarFamily hf⟩ x hpne t hpt
    rw [TauCeti.mem_sectorSet] at hsec
    rcases lt_or_ge r.castSucc q with hlt | hge
    · exact ne_of_lt (hsec.1 r hlt) hr
    · exact ne_of_gt (hsec.2 r hge) hr
  rw [← eval_lastVar_eq_evalRat]
  change p.eval y = 0
  rw [hp0, Polynomial.eval_zero]

private theorem mem_maxSignInvariantCell_of_sector_mem_closure {m : ℕ}
    {F : Finset (MvPolynomial (Fin (m + 1)) ℚ)} {C : Set (Fin m → ℝ)}
    (D : TauCeti.Delineation fun (p : lastVarFamily F) (x : C) ↦
      p.1.map (MvPolynomial.eval₂Hom (Rat.castHom ℝ) x.1))
    {q : Fin (D.count + 1)} {s : C} {t s' : ℝ}
    (hsec : (s, t) ∈ TauCeti.sectorSet D.root q)
    {P : Finset (MvPolynomial (Fin (m + 1)) ℚ)} (hPF : P ⊆ F)
    (hcl : Fin.snoc (α := fun _ ↦ ℝ) s.1 t ∈
      closure (maxSignInvariantCell (P : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s.1 s'))) :
    Fin.snoc (α := fun _ ↦ ℝ) s.1 t ∈
      maxSignInvariantCell (P : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s.1 s') := by
  refine mem_maxSignInvariantCell_of_mem_closure_of_mem_signClass hcl (mem_signClass.2 ?_)
  intro f hf
  have hfF : f ∈ F := hPF hf
  set a := evalRat (Fin.snoc (α := fun _ ↦ ℝ) s.1 t) f
  set b := evalRat (Fin.snoc (α := fun _ ↦ ℝ) s.1 s') f
  have hsign_cell : ∀ z ∈ maxSignInvariantCell (P : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s.1 s'),
      SignType.sign (evalRat z f) = SignType.sign b := fun z hz ↦
    mem_signClass.1 (maxSignInvariantCell_subset_signClass (P : Set _) _ hz) f hf
  rcases lt_trichotomy b 0 with hlt | heq | hgt
  · have hle : a ≤ 0 := by
      have hsub : maxSignInvariantCell (P : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s.1 s') ⊆
          {z | evalRat z f ≤ 0} := fun z hz ↦ by
        have hneg : SignType.sign (evalRat z f) = -1 :=
          (hsign_cell z hz).trans (sign_eq_neg_one_iff.2 hlt)
        exact le_of_lt (sign_eq_neg_one_iff.1 hneg)
      exact closure_minimal hsub (isClosed_le (continuous_evalRat f) continuous_const) hcl
    have hne : a ≠ 0 := fun ha0 ↦
      ne_of_lt hlt (evalRat_eq_zero_of_sector_zero D hsec hfF ha0 s')
    rw [sign_eq_neg_one_iff.2 (lt_of_le_of_ne hle hne), sign_eq_neg_one_iff.2 hlt]
  · have ha0 : a = 0 := by
      have hsub : maxSignInvariantCell (P : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s.1 s') ⊆
          {z | evalRat z f = 0} := fun z hz ↦ by
        have hzero : SignType.sign (evalRat z f) = 0 :=
          (hsign_cell z hz).trans (sign_eq_zero_iff.2 heq)
        exact sign_eq_zero_iff.1 hzero
      exact closure_minimal hsub (isClosed_eq (continuous_evalRat f) continuous_const) hcl
    rw [ha0, heq]
  · have hge : 0 ≤ a := by
      have hsub : maxSignInvariantCell (P : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s.1 s') ⊆
          {z | 0 ≤ evalRat z f} := fun z hz ↦ by
        have hpos : SignType.sign (evalRat z f) = 1 :=
          (hsign_cell z hz).trans (sign_eq_one_iff.2 hgt)
        exact le_of_lt (sign_eq_one_iff.1 hpos)
      exact closure_minimal hsub (isClosed_le continuous_const (continuous_evalRat f)) hcl
    have hne : a ≠ 0 := fun ha0 ↦
      ne_of_gt hgt (evalRat_eq_zero_of_sector_zero D hsec hfF ha0 s')
    rw [sign_eq_one_iff.2 (lt_of_le_of_ne hge hne.symm), sign_eq_one_iff.2 hgt]

private theorem sectionSet_subset_closure_sectorSet_succ {X : Type*} [TopologicalSpace X]
    {count : ℕ} {θ : Fin count → X → ℝ} (hmono : ∀ x, StrictMono fun i ↦ θ i x)
    (r : Fin count) :
    TauCeti.sectionSet θ r ⊆ closure (TauCeti.sectorSet θ r.succ) := by
  rintro ⟨x, t⟩ ht
  rw [TauCeti.mem_sectionSet] at ht
  dsimp only at ht
  subst ht
  have hgap : ∃ d > 0, ∀ ε, 0 < ε → ε < d → (x, θ r x + ε) ∈ TauCeti.sectorSet θ r.succ := by
    by_cases hlt : r.val + 1 < count
    · let r' : Fin count := ⟨r.val + 1, hlt⟩
      refine ⟨θ r' x - θ r x, sub_pos.2 (hmono x (Nat.lt_succ_self r.val)), fun ε hε hεd ↦ ?_⟩
      rw [TauCeti.mem_sectorSet_iff_of_monotone (fun y ↦ (hmono y).monotone)]
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · have hir : i = r := Fin.succ_inj.1 hi
        subst hir
        linarith
      · have hir' : i = r' := Fin.ext (by
          simpa only [Fin.val_castSucc, Fin.val_succ] using congrArg Fin.val hi)
        subst hir'
        linarith
    · refine ⟨1, zero_lt_one, fun ε hε _ ↦ ?_⟩
      rw [TauCeti.mem_sectorSet_iff_of_monotone (fun y ↦ (hmono y).monotone)]
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · have hir : i = r := Fin.succ_inj.1 hi
        subst hir
        linarith
      · exfalso
        have hval : i.val = r.val + 1 := by
          simpa only [Fin.val_castSucc, Fin.val_succ] using congrArg Fin.val hi
        exact hlt (hval ▸ i.isLt)
  obtain ⟨d, hd, hmem⟩ := hgap
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (x, θ r x + d / ((n : ℝ) + 2)))
      Filter.atTop (𝓝 (x, θ r x)) := by
    refine tendsto_const_nhds.prodMk_nhds ?_
    have hzero : Filter.Tendsto (fun n : ℕ ↦ d / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) := by
      have h1 := tendsto_const_nhds (x := d) |>.mul
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1))
      simpa only [Function.comp_def, mul_zero, mul_one_div, Nat.cast_add, Nat.cast_one,
        add_assoc, one_add_one_eq_two] using h1
    simpa only [add_zero] using tendsto_const_nhds.add hzero
  refine mem_closure_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦ hmem _ ?_ ?_)
  · positivity
  · have h2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact div_lt_self hd h2

/-- Any delineating projection operator satisfies Definition 3 (`IsCoveringProjOperator`). -/
theorem isCoveringProjOperator_of_isDelineatingProjOperator
    {proj : ∀ {m k : ℕ}, (Fin k → Finset (MvPolynomial (Fin (m + 1)) ℚ)) →
      (Fin m → ℝ) → (Fin k → ℝ) → Finset (MvPolynomial (Fin m) ℚ)}
    (hdelin : IsDelineatingProjOperator proj) :
    IsCoveringProjOperator proj := by
  classical
  rw [isCoveringProjOperator_iff]
  intro m k P s s' hcov
  set C := maxSignInvariantCell (proj P s s' : Set _) s
  set F := Finset.univ.biUnion P
  obtain ⟨D⟩ := hdelin P s s'
  have hsC : s ∈ C := mem_maxSignInvariantCell_self _ s
  have hC : IsCell C := isCell_maxSignInvariantCell _ s
  have hPF (j : Fin k) :
      (P j : Set (MvPolynomial (Fin (m + 1)) ℚ)) ⊆ (F : Set (MvPolynomial (Fin (m + 1)) ℚ)) :=
    Finset.coe_subset.2 (Finset.subset_biUnion_of_mem (u := P) (Finset.mem_univ j))
  intro z hz
  have hxC : Fin.init z ∈ C := mem_cylinderSet.1 hz
  let x : C := ⟨Fin.init z, hxC⟩
  let t : ℝ := z (Fin.last m)
  have hzt : snocCyl C (x, t) = z := Fin.snoc_init_self z
  have hpart : (x, t) ∈ (⋃ r, TauCeti.sectionSet D.root r) ∪
      ⋃ q, TauCeti.sectorSet D.root q := by
    rw [TauCeti.iUnion_sectionSet_union_iUnion_sectorSet fun y ↦ (D.strictMono_root y).monotone]
    exact mem_univ _
  rcases hpart with hsec | hsect
  · rcases mem_iUnion.1 hsec with ⟨r, hr⟩
    set E := snocCyl C '' TauCeti.sectionSet D.root r
    have hE_cell : IsCell E := isCell_image_sectionSet hC D r
    have hE_inv : IsSignInvariantFor (F : Set _) E := isSignInvariantFor_image_sectionSet D r
    have hpt_E : Fin.snoc (α := fun _ ↦ ℝ) s (D.root r ⟨s, hsC⟩) ∈ E :=
      ⟨(⟨s, hsC⟩, D.root r ⟨s, hsC⟩), TauCeti.mem_sectionSet.2 rfl, rfl⟩
    have hpt_cov : Fin.snoc (α := fun _ ↦ ℝ) s (D.root r ⟨s, hsC⟩) ∈
        ⋃ j, maxSignInvariantCell (P j : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j)) :=
      hcov (by simp only [snoc_mem_cylinderSet, mem_singleton_iff])
    rcases mem_iUnion.1 hpt_cov with ⟨j, hj⟩
    have hsub : E ⊆ maxSignInvariantCell (P j : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j)) :=
      subset_maxSignInvariantCell_of_inter hE_cell (hE_inv.anti (hPF j)) ⟨_, hpt_E, hj⟩
    exact mem_iUnion.2 ⟨j, hsub ⟨(x, t), hr, hzt⟩⟩
  · rcases mem_iUnion.1 hsect with ⟨q, hq⟩
    set E := snocCyl C '' TauCeti.sectorSet D.root q
    have hE_cell : IsCell E := isCell_image_sectorSet hC D q
    have hE_inv : IsSignInvariantFor (F : Set _) E := isSignInvariantFor_image_sectorSet D q
    obtain ⟨g, -, hg⟩ :=
      TauCeti.exists_continuous_forall_mem_sectorSet D.continuous_root D.strictMono_root q
    have hpt_E : Fin.snoc (α := fun _ ↦ ℝ) s (g ⟨s, hsC⟩) ∈ E :=
      ⟨(⟨s, hsC⟩, g ⟨s, hsC⟩), hg ⟨s, hsC⟩, rfl⟩
    have hpt_cov : Fin.snoc (α := fun _ ↦ ℝ) s (g ⟨s, hsC⟩) ∈
        ⋃ j, maxSignInvariantCell (P j : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j)) :=
      hcov (by simp only [snoc_mem_cylinderSet, mem_singleton_iff])
    rcases mem_iUnion.1 hpt_cov with ⟨j, hj⟩
    have hsub : E ⊆ maxSignInvariantCell (P j : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j)) :=
      subset_maxSignInvariantCell_of_inter hE_cell (hE_inv.anti (hPF j)) ⟨_, hpt_E, hj⟩
    exact mem_iUnion.2 ⟨j, hsub ⟨(x, t), hq, hzt⟩⟩

/-- **Core closure-covering extension lemma for delineating projections.**
If `proj` delineates `⋃ j, P j` over `C = S(proj(P, s, s'), s)` and the closures of
`S(Pⱼ, (s, s'ⱼ))` cover `{s} × ℝ`, then they cover the entire cylinder `C × ℝ`. -/
theorem cylinderSet_subset_iUnion_closure_of_isDelineatingProjOperator
    {proj : ∀ {m k : ℕ}, (Fin k → Finset (MvPolynomial (Fin (m + 1)) ℚ)) →
      (Fin m → ℝ) → (Fin k → ℝ) → Finset (MvPolynomial (Fin m) ℚ)}
    (hdelin : IsDelineatingProjOperator proj)
    {m k : ℕ} (P : Fin k → Finset (MvPolynomial (Fin (m + 1)) ℚ))
    (s : Fin m → ℝ) (s' : Fin k → ℝ)
    (hcov : cylinderSet ({s} : Set (Fin m → ℝ)) ⊆
      ⋃ j, closure (maxSignInvariantCell (P j : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j)))) :
    cylinderSet (maxSignInvariantCell (proj P s s' : Set _) s) ⊆
      ⋃ j, closure (maxSignInvariantCell (P j : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j))) := by
  classical
  set C := maxSignInvariantCell (proj P s s' : Set _) s
  set F := Finset.univ.biUnion P
  obtain ⟨D⟩ := hdelin P s s'
  have hsC : s ∈ C := mem_maxSignInvariantCell_self _ s
  have hC : IsCell C := isCell_maxSignInvariantCell _ s
  have hPF (j : Fin k) : P j ⊆ F := Finset.subset_biUnion_of_mem P (Finset.mem_univ j)
  -- Step 1: Every sector over `C` is contained in some cell `S(Pⱼ, (s, s'ⱼ))`.
  have hsector : ∀ q : Fin (D.count + 1),
      ∃ j : Fin k, snocCyl C '' TauCeti.sectorSet D.root q ⊆
        maxSignInvariantCell (P j : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j)) := by
    intro q
    obtain ⟨g, -, hg⟩ :=
      TauCeti.exists_continuous_forall_mem_sectorSet D.continuous_root D.strictMono_root q
    have hpt_cov : Fin.snoc (α := fun _ ↦ ℝ) s (g ⟨s, hsC⟩) ∈
        ⋃ j, closure (maxSignInvariantCell (P j : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j))) :=
      hcov (by simp only [snoc_mem_cylinderSet, mem_singleton_iff])
    rcases mem_iUnion.1 hpt_cov with ⟨j, hj_cl⟩
    have hj_mem : Fin.snoc (α := fun _ ↦ ℝ) s (g ⟨s, hsC⟩) ∈
        maxSignInvariantCell (P j : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j)) :=
      mem_maxSignInvariantCell_of_sector_mem_closure D (hg ⟨s, hsC⟩) (hPF j) hj_cl
    refine ⟨j, subset_maxSignInvariantCell_of_inter (isCell_image_sectorSet hC D q)
      ((isSignInvariantFor_image_sectorSet D q).anti (Finset.coe_subset.2 (hPF j)))
      ⟨_, ⟨(⟨s, hsC⟩, g ⟨s, hsC⟩), hg ⟨s, hsC⟩, rfl⟩, hj_mem⟩⟩
  -- Step 2: Every point of `C × ℝ` lies either in a sector (covered by Step 1) or in a section
  -- (which lies in the closure of the adjacent sector `r.succ`).
  intro z hz
  let x : C := ⟨Fin.init z, mem_cylinderSet.1 hz⟩
  let t : ℝ := z (Fin.last m)
  have hzt : snocCyl C (x, t) = z := Fin.snoc_init_self z
  have hpart : (x, t) ∈ (⋃ r, TauCeti.sectionSet D.root r) ∪
      ⋃ q, TauCeti.sectorSet D.root q := by
    rw [TauCeti.iUnion_sectionSet_union_iUnion_sectorSet fun y ↦ (D.strictMono_root y).monotone]
    exact mem_univ _
  rcases hpart with hsec | hsect
  · rcases mem_iUnion.1 hsec with ⟨r, hr⟩
    obtain ⟨j, hj⟩ := hsector r.succ
    have hz_cl : z ∈ closure (snocCyl C '' TauCeti.sectorSet D.root r.succ) := by
      rw [← hzt]
      exact image_closure_subset_closure_image (continuous_snocCyl C)
        ⟨(x, t), sectionSet_subset_closure_sectorSet_succ D.strictMono_root r hr, rfl⟩
    exact mem_iUnion.2 ⟨j, closure_mono hj hz_cl⟩
  · rcases mem_iUnion.1 hsect with ⟨q, hq⟩
    obtain ⟨j, hj⟩ := hsector q
    exact mem_iUnion.2 ⟨j, subset_closure (hj ⟨(x, t), hq, hzt⟩)⟩

/-- **Theorem 3 (`thm:calc-ext`, `main.tex:575-593`) for any delineating projection operator.**
If `{s} × ℝ ⊆ ⋃ j, cl(S(Pⱼ, (s, s'ⱼ)))` and each `cl(S(Pⱼ, (s, s'ⱼ)))` is UNSAT for `φ`, then
`cl(S(proj(P, s, s'), s))` is UNSAT for `φ`. -/
theorem calc_ext_unsat_of_isDelineatingProjOperator
    {proj : ∀ {m k : ℕ}, (Fin k → Finset (MvPolynomial (Fin (m + 1)) ℚ)) →
      (Fin m → ℝ) → (Fin k → ℝ) → Finset (MvPolynomial (Fin m) ℚ)}
    (hdelin : IsDelineatingProjOperator proj)
    {n m k : ℕ} (hi : m + 1 ≤ n) (φ : Formula n)
    (P : Fin k → Finset (MvPolynomial (Fin (m + 1)) ℚ))
    (s : Fin m → ℝ) (s' : Fin k → ℝ)
    (hcov : cylinderSet ({s} : Set (Fin m → ℝ)) ⊆
      ⋃ j, closure (maxSignInvariantCell (P j : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j))))
    (hunsat : ∀ j, IsUnsat φ hi
      (closure (maxSignInvariantCell (P j : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j))))) :
    IsUnsat φ (Nat.le_of_succ_le hi)
      (closure (maxSignInvariantCell (proj P s s' : Set _) s)) := by
  have hbase : cylinderSet (maxSignInvariantCell (proj P s s' : Set _) s) ⊆
      ⋃ j, closure (maxSignInvariantCell (P j : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j))) :=
    cylinderSet_subset_iUnion_closure_of_isDelineatingProjOperator hdelin P s s' hcov
  have hclosed : cylinderSet (closure (maxSignInvariantCell (proj P s s' : Set _) s)) ⊆
      ⋃ j, closure (maxSignInvariantCell (P j : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j))) :=
    closure_cylinderSet_subset_iUnion_of_isClosed (fun _ ↦ isClosed_closure) hbase
  exact ((isUnsat_iUnion hunsat).mono hclosed).of_cylinderSet

/-- `collinsCoveringProj` is a delineating projection operator (via Collins delineability,
`TauCeti.nonempty_delineation_of_signInvariant_collinsProjection`). -/
theorem isDelineatingProjOperator_collinsCoveringProj :
    IsDelineatingProjOperator (fun P _ _ ↦ collinsCoveringProj P) := by
  classical
  intro m k P s _
  refine TauCeti.nonempty_delineation_of_signInvariant_collinsProjection
    (isCell_maxSignInvariantCell (collinsCoveringProj P : Set _) s).isPreconnected ?_
  intro q hq
  have hinv := (isSignInvariantFor_maxSignInvariantCell
    (collinsCoveringProj P : Set _) s).signInvariant (Finset.mem_coe.2 hq)
  simpa only [evalRat_eq_eval₂] using hinv

/-- `collinsCoveringProj` satisfies **Definition 3** (`IsCoveringProjOperator`,
`main.tex:485-487`). -/
theorem isCoveringProjOperator_collinsCoveringProj :
    IsCoveringProjOperator (fun P _ _ ↦ collinsCoveringProj P) :=
  isCoveringProjOperator_of_isDelineatingProjOperator
    isDelineatingProjOperator_collinsCoveringProj

/-- Boundary-addition invariance of `collinsCoveringProj` (`main.tex:590`): adding extra cells
whose defining polynomial sets duplicate existing sets `P j` leaves the projection unchanged. -/
theorem collinsCoveringProj_extend_eq {m k l : ℕ}
    (P : Fin k → Finset (MvPolynomial (Fin (m + 1)) ℚ))
    (Q : Fin l → Finset (MvPolynomial (Fin (m + 1)) ℚ))
    (hPQ : ∀ r, ∃ j, Q r = P j) :
    collinsCoveringProj (Fin.append P Q) = collinsCoveringProj P := by
  classical
  unfold collinsCoveringProj collinsProj lastVarFamily
  congr 2
  ext f
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    refine Fin.addCases (fun j ↦ ?_) (fun r ↦ ?_) i hi
    · intro hj
      rw [Fin.append_left] at hj
      exact ⟨j, hj⟩
    · intro hr
      rw [Fin.append_right] at hr
      obtain ⟨j, hj⟩ := hPQ r
      exact ⟨j, hj ▸ hr⟩
  · rintro ⟨j, hj⟩
    refine ⟨Fin.castAdd l j, ?_⟩
    simpa only [Fin.append_left] using hj

/-- **Theorem 1 (`thm:calc`, `main.tex:491-496`)** instantiated for `collinsCoveringProj`. -/
theorem calc_unsat {n m k : ℕ} (hi : m + 1 ≤ n) (φ : Formula n)
    (P : Fin k → Finset (MvPolynomial (Fin (m + 1)) ℚ))
    (s : Fin m → ℝ) (s' : Fin k → ℝ)
    (hcov : cylinderSet ({s} : Set (Fin m → ℝ)) ⊆
      ⋃ j, maxSignInvariantCell (P j : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j)))
    (hunsat : ∀ j, IsUnsat φ hi
      (maxSignInvariantCell (P j : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j)))) :
    IsUnsat φ (Nat.le_of_succ_le hi) (maxSignInvariantCell (collinsCoveringProj P : Set _) s) :=
  calc_unsat_of_isCoveringProjOperator isCoveringProjOperator_collinsCoveringProj
    hi φ P s s' hcov hunsat

/-- **Theorem 3 (`thm:calc-ext`, `main.tex:575-593`)** instantiated for `collinsCoveringProj`. -/
theorem calc_ext_unsat {n m k : ℕ} (hi : m + 1 ≤ n) (φ : Formula n)
    (P : Fin k → Finset (MvPolynomial (Fin (m + 1)) ℚ))
    (s : Fin m → ℝ) (s' : Fin k → ℝ)
    (hcov : cylinderSet ({s} : Set (Fin m → ℝ)) ⊆
      ⋃ j, closure (maxSignInvariantCell (P j : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j))))
    (hunsat : ∀ j, IsUnsat φ hi
      (closure (maxSignInvariantCell (P j : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j))))) :
    IsUnsat φ (Nat.le_of_succ_le hi)
      (closure (maxSignInvariantCell (collinsCoveringProj P : Set _) s)) :=
  calc_ext_unsat_of_isDelineatingProjOperator isDelineatingProjOperator_collinsCoveringProj
    hi φ P s s' hcov hunsat

/-! ### Algorithmic Boolean flag propagation (`main.tex:597`) -/

/-- The cell represented by a polynomial set `P`, sample `z`, and closedness flag `closed`:
`closure (S(P, z))` when `closed = true`, and `S(P, z)` when `closed = false` (`main.tex:597`). -/
noncomputable def flaggedCell {i : ℕ} (closed : Bool) (P : Finset (MvPolynomial (Fin i) ℚ))
    (z : Fin i → ℝ) : Set (Fin i → ℝ) :=
  if closed then closure (maxSignInvariantCell (P : Set _) z)
  else maxSignInvariantCell (P : Set _) z

/-- **Algorithmic flag propagation rule (`main.tex:597`).**
Given parent flags `closed : Fin k → Bool` whose flagged cells are UNSAT for `φ`:
* when all parent flags are `true` and the closed cells cover `{s} × ℝ`, the derived base cell
  inherits `true` (`closure (S(collinsCoveringProj P, s))` is UNSAT for `φ`, via Theorem 3);
* when some parent flag is `false` and the unclosed cells cover `{s} × ℝ`, the derived base cell
  inherits `false` (`S(collinsCoveringProj P, s)` is UNSAT for `φ`, via Theorem 1). -/
theorem isUnsat_flaggedCell_propagation {n m k : ℕ} (hi : m + 1 ≤ n) (φ : Formula n)
    (P : Fin k → Finset (MvPolynomial (Fin (m + 1)) ℚ))
    (s : Fin m → ℝ) (s' : Fin k → ℝ) (closed : Fin k → Bool)
    (hcov : cylinderSet ({s} : Set (Fin m → ℝ)) ⊆
      ⋃ j, flaggedCell (decide (∀ l, closed l = true)) (P j)
        (Fin.snoc (α := fun _ ↦ ℝ) s (s' j)))
    (hunsat : ∀ j, IsUnsat φ hi
      (flaggedCell (closed j) (P j) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j)))) :
    IsUnsat φ (Nat.le_of_succ_le hi)
      (flaggedCell (decide (∀ j, closed j = true)) (collinsCoveringProj P) s) := by
  by_cases hall : ∀ j, closed j = true
  · have hdec : decide (∀ l, closed l = true) = true := decide_eq_true hall
    simp only [flaggedCell, hdec, ite_true] at hcov ⊢
    refine calc_ext_unsat hi φ P s s' hcov fun j ↦ ?_
    have hj := hunsat j
    simp only [flaggedCell, hall j, ite_true] at hj
    exact hj
  · have hdec : decide (∀ l, closed l = true) = false := decide_eq_false hall
    simp only [flaggedCell, hdec, Bool.false_eq_true, ↓reduceIte] at hcov ⊢
    refine calc_unsat hi φ P s s' hcov fun j ↦ ?_
    have hj := hunsat j
    unfold flaggedCell at hj
    split_ifs at hj
    · exact hj.mono subset_closure
    · exact hj

/-! ### Formalization-note witnesses on Definition 3 and Theorem 3's proof sketch -/

private theorem snoc1_zero (s : Fin 1 → ℝ) (t : ℝ) :
    Fin.snoc (α := fun _ ↦ ℝ) s t 0 = s 0 :=
  Fin.snoc_castSucc (α := fun _ ↦ ℝ) t s 0

private theorem snoc1_one (s : Fin 1 → ℝ) (t : ℝ) :
    Fin.snoc (α := fun _ ↦ ℝ) s t 1 = t :=
  Fin.snoc_last (α := fun _ ↦ ℝ) t s

/-- **Counterexample showing Definition 3 alone does not force Theorem 3.**
There exists a function `proj` satisfying `IsCoveringProjOperator` (Definition 3,
`main.tex:485-487`), a QFNRA formula `φ` in `2` variables, finite sets `P₀, P₁ ⊆ ℚ[x₁, x₂]`,
`s ∈ ℝ¹`, and `s'₀, s'₁ ∈ ℝ` such that `{s} × ℝ ⊆ cl(S(P₀, (s, s'₀))) ∪ cl(S(P₁, (s, s'₁)))`
and both closures are UNSAT for `φ`, yet `cl(S(proj(P, s, s'), s))` is NOT UNSAT for `φ`. -/
theorem exists_isCoveringProjOperator_not_calc_ext :
    ∃ (proj : ∀ {m k : ℕ}, (Fin k → Finset (MvPolynomial (Fin (m + 1)) ℚ)) →
        (Fin m → ℝ) → (Fin k → ℝ) → Finset (MvPolynomial (Fin m) ℚ)),
      IsCoveringProjOperator proj ∧
      ∃ (φ : Formula 2) (P : Fin 2 → Finset (MvPolynomial (Fin 2) ℚ))
        (s : Fin 1 → ℝ) (s' : Fin 2 → ℝ),
        cylinderSet ({s} : Set (Fin 1 → ℝ)) ⊆
          ⋃ j, closure (maxSignInvariantCell (P j : Set _)
            (Fin.snoc (α := fun _ ↦ ℝ) s (s' j))) ∧
        (∀ j, IsUnsat φ (le_refl 2)
          (closure (maxSignInvariantCell (P j : Set _)
            (Fin.snoc (α := fun _ ↦ ℝ) s (s' j))))) ∧
        ¬ IsUnsat φ (Nat.le_of_succ_le (le_refl 2))
          (closure (maxSignInvariantCell (proj P s s' : Set _) s)) := by
  classical
  let proj : ∀ {m k : ℕ}, (Fin k → Finset (MvPolynomial (Fin (m + 1)) ℚ)) →
      (Fin m → ℝ) → (Fin k → ℝ) → Finset (MvPolynomial (Fin m) ℚ) :=
    fun P s s' ↦
      if cylinderSet ({s} : Set (Fin _ → ℝ)) ⊆
          ⋃ j, maxSignInvariantCell (P j : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j))
      then collinsCoveringProj P
      else ∅
  have hproj : IsCoveringProjOperator proj := by
    rw [isCoveringProjOperator_iff]
    intro m k P s s' hcov
    simp only [proj, hcov, ite_true]
    exact isCoveringProjOperator_iff.1 isCoveringProjOperator_collinsCoveringProj P s s' hcov
  let φ : Formula 2 := .atom ⟨X 0, .gt⟩
  let Q : Finset (MvPolynomial (Fin 2) ℚ) := {X 0, X 1}
  let P : Fin 2 → Finset (MvPolynomial (Fin 2) ℚ) := fun _ ↦ Q
  let s : Fin 1 → ℝ := fun _ ↦ 0
  let s' : Fin 2 → ℝ := ![-1, 1]
  have hS0 : maxSignInvariantCell (Q : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (-1)) =
      {z : Fin 2 → ℝ | z 0 = 0 ∧ z 1 < 0} := by
    have hcell : IsCell ({z : Fin 2 → ℝ | z 0 = 0 ∧ z 1 < 0} : Set (Fin 2 → ℝ)) := by
      have himg : ({z : Fin 2 → ℝ | z 0 = 0 ∧ z 1 < 0} : Set (Fin 2 → ℝ)) =
          (fun t : ℝ ↦ ![0, t]) '' Iio 0 := by
        ext z
        simp only [mem_ofPred_eq, mem_image, mem_Iio]
        constructor
        · rintro ⟨h0, h1⟩
          refine ⟨z 1, h1, ?_⟩
          funext k
          fin_cases k
          · exact h0.symm
          · rfl
        · rintro ⟨t, ht, rfl⟩
          exact ⟨rfl, ht⟩
      rw [himg]
      refine isCell_of_isConnected
        (isConnected_Iio.image _ (continuous_pi fun k ↦ ?_).continuousOn)
      fin_cases k
      · exact continuous_const
      · exact continuous_id
    have hmem : Fin.snoc (α := fun _ ↦ ℝ) s (-1) ∈ {z : Fin 2 → ℝ | z 0 = 0 ∧ z 1 < 0} := by
      simp only [mem_ofPred_eq, snoc1_zero, snoc1_one, s]
      norm_num
    have hinv : IsSignInvariantFor (Q : Set _) {z : Fin 2 → ℝ | z 0 = 0 ∧ z 1 < 0} := by
      rw [isSignInvariantFor_iff]
      intro p hp
      refine TauCeti.signInvariant_def.2 fun x hx y hy ↦ ?_
      simp only [Q, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
        mem_singleton_iff] at hp
      rcases hp with rfl | rfl
      · simp only [evalRat_X, hx.1, hy.1]
      · simp only [evalRat_X, sign_eq_neg_one_iff.2 hx.2, sign_eq_neg_one_iff.2 hy.2]
    refine Subset.antisymm (fun z hz ↦ ?_) (subset_maxSignInvariantCell hcell hmem hinv)
    have hsc := mem_signClass.1
      (maxSignInvariantCell_subset_signClass (Q : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (-1)) hz)
    have h0 := hsc (X 0) (by simp [Q])
    have h1 := hsc (X 1) (by simp [Q])
    simp only [evalRat_X, snoc1_zero, snoc1_one, s] at h0 h1
    exact ⟨sign_eq_zero_iff.1 (h0.trans (sign_eq_zero_iff.2 rfl)),
      sign_eq_neg_one_iff.1 (h1.trans (sign_eq_neg_one_iff.2 (by norm_num)))⟩
  have hS1 : maxSignInvariantCell (Q : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s 1) =
      {z : Fin 2 → ℝ | z 0 = 0 ∧ 0 < z 1} := by
    have hcell : IsCell ({z : Fin 2 → ℝ | z 0 = 0 ∧ 0 < z 1} : Set (Fin 2 → ℝ)) := by
      have himg : ({z : Fin 2 → ℝ | z 0 = 0 ∧ 0 < z 1} : Set (Fin 2 → ℝ)) =
          (fun t : ℝ ↦ ![0, t]) '' Ioi 0 := by
        ext z
        simp only [mem_ofPred_eq, mem_image, mem_Ioi]
        constructor
        · rintro ⟨h0, h1⟩
          refine ⟨z 1, h1, ?_⟩
          funext k
          fin_cases k
          · exact h0.symm
          · rfl
        · rintro ⟨t, ht, rfl⟩
          exact ⟨rfl, ht⟩
      rw [himg]
      refine isCell_of_isConnected
        (isConnected_Ioi.image _ (continuous_pi fun k ↦ ?_).continuousOn)
      fin_cases k
      · exact continuous_const
      · exact continuous_id
    have hmem : Fin.snoc (α := fun _ ↦ ℝ) s 1 ∈ {z : Fin 2 → ℝ | z 0 = 0 ∧ 0 < z 1} := by
      simp only [mem_ofPred_eq, snoc1_zero, snoc1_one, s]
      norm_num
    have hinv : IsSignInvariantFor (Q : Set _) {z : Fin 2 → ℝ | z 0 = 0 ∧ 0 < z 1} := by
      rw [isSignInvariantFor_iff]
      intro p hp
      refine TauCeti.signInvariant_def.2 fun x hx y hy ↦ ?_
      simp only [Q, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
        mem_singleton_iff] at hp
      rcases hp with rfl | rfl
      · simp only [evalRat_X, hx.1, hy.1]
      · simp only [evalRat_X, sign_eq_one_iff.2 hx.2, sign_eq_one_iff.2 hy.2]
    refine Subset.antisymm (fun z hz ↦ ?_) (subset_maxSignInvariantCell hcell hmem hinv)
    have hsc := mem_signClass.1
      (maxSignInvariantCell_subset_signClass (Q : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s 1) hz)
    have h0 := hsc (X 0) (by simp [Q])
    have h1 := hsc (X 1) (by simp [Q])
    simp only [evalRat_X, snoc1_zero, snoc1_one, s] at h0 h1
    exact ⟨sign_eq_zero_iff.1 (h0.trans (sign_eq_zero_iff.2 rfl)),
      sign_eq_one_iff.1 (h1.trans (sign_eq_one_iff.2 (by norm_num)))⟩
  have hcl0_sub : closure (maxSignInvariantCell (P 0 : Set _)
      (Fin.snoc (α := fun _ ↦ ℝ) s (s' 0))) ⊆ {z : Fin 2 → ℝ | z 0 = 0} := by
    have hEq : maxSignInvariantCell (P 0 : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' 0)) =
        {z : Fin 2 → ℝ | z 0 = 0 ∧ z 1 < 0} := hS0
    rw [hEq]
    exact closure_minimal (fun z hz ↦ hz.1) (isClosed_eq (continuous_apply 0) continuous_const)
  have hcl1_sub : closure (maxSignInvariantCell (P 1 : Set _)
      (Fin.snoc (α := fun _ ↦ ℝ) s (s' 1))) ⊆ {z : Fin 2 → ℝ | z 0 = 0} := by
    have hEq : maxSignInvariantCell (P 1 : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' 1)) =
        {z : Fin 2 → ℝ | z 0 = 0 ∧ 0 < z 1} := hS1
    rw [hEq]
    exact closure_minimal (fun z hz ↦ hz.1) (isClosed_eq (continuous_apply 0) continuous_const)
  have hnot_open_cov : ¬ (cylinderSet ({s} : Set (Fin 1 → ℝ)) ⊆
      ⋃ j, maxSignInvariantCell (P j : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j))) := by
    intro h
    have h00 : Fin.snoc (α := fun _ ↦ ℝ) s 0 ∈
        ⋃ j, maxSignInvariantCell (P j : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j)) :=
      h (by simp only [snoc_mem_cylinderSet, mem_singleton_iff])
    rcases mem_iUnion.1 h00 with ⟨j, hj⟩
    fin_cases j
    · change Fin.snoc (α := fun _ ↦ ℝ) s 0 ∈
        maxSignInvariantCell (Q : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (-1)) at hj
      rw [hS0] at hj
      have : (0 : ℝ) < 0 := by simpa only [mem_ofPred_eq, snoc1_one] using hj.2
      exact lt_irrefl _ this
    · change Fin.snoc (α := fun _ ↦ ℝ) s 0 ∈
        maxSignInvariantCell (Q : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s 1) at hj
      rw [hS1] at hj
      have : (0 : ℝ) < 0 := by simpa only [mem_ofPred_eq, snoc1_one] using hj.2
      exact lt_irrefl _ this
  refine ⟨proj, hproj, φ, P, s, s', ?_, ?_, ?_⟩
  · intro z hz
    have hz0 : z 0 = 0 := by
      have hinit : Fin.init z = s := mem_singleton_iff.1 (mem_cylinderSet.1 hz)
      simpa only [Fin.init, Fin.castSucc_zero, s] using congrFun hinit 0
    rcases le_or_gt (z 1) 0 with hle | hgt
    · refine mem_iUnion.2 ⟨0, ?_⟩
      rw [show P 0 = Q from rfl, show s' 0 = -1 from rfl, hS0]
      have hlim : Filter.Tendsto (fun n : ℕ ↦ ![0, z 1 - 1 / ((n : ℝ) + 1)])
          Filter.atTop (𝓝 z) := by
        rw [tendsto_pi_nhds]
        intro k
        fin_cases k
        · change Filter.Tendsto (fun _ : ℕ ↦ (0 : ℝ)) Filter.atTop (𝓝 (z 0))
          simpa only [hz0] using tendsto_const_nhds
        · change Filter.Tendsto (fun n : ℕ ↦ z 1 - 1 / ((n : ℝ) + 1)) Filter.atTop (𝓝 (z 1))
          have hsub := tendsto_const_nhds (x := z 1) |>.sub
            tendsto_one_div_add_atTop_nhds_zero_nat
          simpa only [sub_zero] using hsub
      refine mem_closure_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦ ⟨rfl, ?_⟩)
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      change z 1 - 1 / ((n : ℝ) + 1) < 0
      linarith
    · refine mem_iUnion.2 ⟨1, ?_⟩
      rw [show P 1 = Q from rfl, show s' 1 = 1 from rfl, hS1]
      exact subset_closure ⟨hz0, hgt⟩
  · intro j
    rw [isUnsat_full_iff]
    intro z hz hholds
    have hz0 : z 0 = 0 := by
      fin_cases j
      · exact hcl0_sub hz
      · exact hcl1_sub hz
    have hgt : 0 < z 0 := by
      simpa only [φ, Formula.holds_atom, Constraint.holds_iff, ConstraintRel.holds_gt,
        evalRat_X] using hholds
    exact lt_irrefl (0 : ℝ) (hz0 ▸ hgt)
  · intro hunsat
    have hproj_eq : proj P s s' = ∅ := by simp only [proj, hnot_open_cov, ↓reduceIte]
    have huniv : maxSignInvariantCell (proj P s s' : Set _) s = univ := by
      rw [hproj_eq]
      refine Subset.antisymm (subset_univ _)
        (subset_maxSignInvariantCell (isCell_of_isConnected isConnected_univ) (mem_univ s) ?_)
      rw [isSignInvariantFor_iff]
      intro p hp
      simp only [Finset.coe_empty, mem_empty_iff_false] at hp
    have h1 : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈
        closure (maxSignInvariantCell (proj P s s' : Set _) s) := by
      rw [huniv, closure_univ]
      exact mem_univ _
    have hholds : φ.Holds ![1, 0] := by
      simp only [φ, Formula.holds_atom, Constraint.holds_iff, ConstraintRel.holds_gt, evalRat_X,
        Matrix.cons_val_zero]
      norm_num
    refine (isUnsat_iff.1 hunsat) (fun _ ↦ 1) h1 ![1, 0] ?_ hholds
    funext k
    fin_cases k
    simp only [projCoords_apply]
    rfl

/-- **Counterexample refuting the proof-sketch subclaim (`main.tex:584`).**
For `p(x₁, x₂) = (4 x₂ - x₁²)(x₁² + x₂² - 1) ∈ ℚ[x₁, x₂]`, the point `(0, 0)` lies in
`bound(S({p}, (0, 1/2)))`, yet `S({p}, (0, 0))` contains `(2, 1) ∉ cl(S({p}, (0, 1/2)))`.
In particular, `S({p}, (0, 0)) ⊈ cl(S({p}, (0, 1/2)))` and
`S({p}, (0, 0)) ⊈ bound(S({p}, (0, 1/2)))`. -/
theorem exists_boundary_cell_not_subset_closure :
    ∃ (P : Finset (MvPolynomial (Fin 2) ℚ)) (s : Fin 1 → ℝ) (s₁ s₂ : ℝ),
      Fin.snoc (α := fun _ ↦ ℝ) s s₂ ∈
        frontier (maxSignInvariantCell (P : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s s₁)) ∧
      ¬ (maxSignInvariantCell (P : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s s₂) ⊆
          closure (maxSignInvariantCell (P : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s s₁))) := by
  let p : MvPolynomial (Fin 2) ℚ :=
    (C 4 * X 1 - X 0 ^ 2) * (X 0 ^ 2 + X 1 ^ 2 - 1)
  let P : Finset (MvPolynomial (Fin 2) ℚ) := {p}
  let s : Fin 1 → ℝ := fun _ ↦ 0
  have heval (z : Fin 2 → ℝ) :
      evalRat z p = (4 * z 1 - z 0 ^ 2) * (z 0 ^ 2 + z 1 ^ 2 - 1) := by
    simp only [p, evalRat_mul, evalRat_sub, evalRat_add, evalRat_pow, evalRat_C, evalRat_one,
      evalRat_X, Rat.cast_ofNat]
  refine ⟨P, s, 1 / 2, 0, ?_, ?_⟩
  · -- Show `(0, 0) ∈ frontier (S({p}, (0, 1/2)))`.
    have hp_mid : evalRat (Fin.snoc (α := fun _ ↦ ℝ) s (1 / 2)) p = -(3 / 2 : ℝ) := by
      rw [heval, snoc1_zero, snoc1_one]
      simp only [s]
      norm_num
    have hseg : ∀ t ∈ Ioo (0 : ℝ) 1,
        Fin.snoc (α := fun _ ↦ ℝ) s t ∈
          maxSignInvariantCell (P : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (1 / 2)) := by
      have hcont_seg : Continuous (fun t : ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) s t) := by
        simpa only [Function.comp_def, id_eq] using
          continuous_finSnoc.comp (continuous_const.prodMk (continuous_id (X := ℝ)))
      have hcell : IsCell ((fun t : ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) s t) '' Ioo (0 : ℝ) 1) :=
        isCell_of_isConnected
          ((isConnected_Ioo (by norm_num : (0 : ℝ) < 1)).image _ hcont_seg.continuousOn)
      have hmem : Fin.snoc (α := fun _ ↦ ℝ) s (1 / 2) ∈
          (fun t : ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) s t) '' Ioo (0 : ℝ) 1 :=
        ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
      have hinv : IsSignInvariantFor (P : Set _)
          ((fun t : ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) s t) '' Ioo (0 : ℝ) 1) := by
        rw [isSignInvariantFor_iff]
        intro q hq
        refine TauCeti.signInvariant_def.2 fun x hx y hy ↦ ?_
        simp only [P, Finset.coe_singleton, mem_singleton_iff] at hq
        subst hq
        rcases hx with ⟨a, ⟨ha0, ha1⟩, rfl⟩
        rcases hy with ⟨b, ⟨hb0, hb1⟩, rfl⟩
        have hpa : evalRat (Fin.snoc (α := fun _ ↦ ℝ) s a) p < 0 := by
          rw [heval, snoc1_zero, snoc1_one]
          have : a ^ 2 < 1 := by nlinarith
          simp only [s]
          nlinarith
        have hpb : evalRat (Fin.snoc (α := fun _ ↦ ℝ) s b) p < 0 := by
          rw [heval, snoc1_zero, snoc1_one]
          have : b ^ 2 < 1 := by nlinarith
          simp only [s]
          nlinarith
        rw [sign_eq_neg_one_iff.2 hpa, sign_eq_neg_one_iff.2 hpb]
      intro t ht
      exact subset_maxSignInvariantCell hcell hmem hinv ⟨t, ht, rfl⟩
    refine ⟨?_, ?_⟩
    · have hlim : Filter.Tendsto (fun n : ℕ ↦ Fin.snoc (α := fun _ ↦ ℝ) s (1 / ((n : ℝ) + 2)))
          Filter.atTop (𝓝 (Fin.snoc (α := fun _ ↦ ℝ) s 0)) := by
        have hzero : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) := by
          have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
            (Filter.tendsto_add_atTop_nat 1)
          simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc,
            one_add_one_eq_two] using h1
        exact (continuous_finSnoc.tendsto (s, (0 : ℝ))).comp
          ((tendsto_const_nhds (x := s)).prodMk_nhds hzero)
      refine mem_closure_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦ hseg _ ⟨?_, ?_⟩)
      · positivity
      · have h2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        exact (div_lt_one (by positivity)).2 h2
    · intro hint
      have hmem : Fin.snoc (α := fun _ ↦ ℝ) s 0 ∈
          maxSignInvariantCell (P : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (1 / 2)) :=
        interior_subset hint
      have hsign := mem_signClass.1
        (maxSignInvariantCell_subset_signClass (P : Set _)
          (Fin.snoc (α := fun _ ↦ ℝ) s (1 / 2)) hmem) p (Finset.mem_singleton_self p)
      have hp0 : evalRat (Fin.snoc (α := fun _ ↦ ℝ) s 0) p = 0 := by
        rw [heval, snoc1_zero, snoc1_one]
        simp only [s]
        norm_num
      rw [hp0, hp_mid, sign_eq_zero_iff.2 rfl, sign_eq_neg_one_iff.2 (by norm_num)] at hsign
      exact absurd hsign (by decide)
  · -- Show `(2, 1) ∈ S({p}, (0, 0))` while `(2, 1) ∉ closure (S({p}, (0, 1/2)))`.
    intro hsub
    have hparab : ∀ t : ℝ,
        ![t, t ^ 2 / 4] ∈ maxSignInvariantCell (P : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s 0) := by
      have hcell : IsCell ((fun t : ℝ ↦ (![t, t ^ 2 / 4] : Fin 2 → ℝ)) '' univ) := by
        refine isCell_of_isConnected
          (isConnected_univ.image _ (continuous_pi fun k ↦ ?_).continuousOn)
        fin_cases k
        · exact continuous_id
        · exact (continuous_pow 2).div_const 4
      have hmem : Fin.snoc (α := fun _ ↦ ℝ) s 0 ∈
          (fun t : ℝ ↦ (![t, t ^ 2 / 4] : Fin 2 → ℝ)) '' univ := by
        refine ⟨0, mem_univ 0, ?_⟩
        funext k
        fin_cases k
        · change (0 : ℝ) = Fin.snoc (α := fun _ ↦ ℝ) s 0 0
          rw [snoc1_zero]
        · change (0 : ℝ) ^ 2 / 4 = Fin.snoc (α := fun _ ↦ ℝ) s 0 1
          rw [snoc1_one]
          norm_num
      have hinv : IsSignInvariantFor (P : Set _)
          ((fun t : ℝ ↦ (![t, t ^ 2 / 4] : Fin 2 → ℝ)) '' univ) := by
        rw [isSignInvariantFor_iff]
        intro q hq
        refine TauCeti.signInvariant_def.2 fun x hx y hy ↦ ?_
        simp only [P, Finset.coe_singleton, mem_singleton_iff] at hq
        subst hq
        rcases hx with ⟨a, _, rfl⟩
        rcases hy with ⟨b, _, rfl⟩
        have hpa : evalRat ![a, a ^ 2 / 4] p = 0 := by
          rw [heval]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          ring
        have hpb : evalRat ![b, b ^ 2 / 4] p = 0 := by
          rw [heval]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          ring
        rw [hpa, hpb]
      intro t
      exact subset_maxSignInvariantCell hcell hmem hinv ⟨t, mem_univ t, rfl⟩
    have h21_mem : (![2, 1] : Fin 2 → ℝ) ∈
        maxSignInvariantCell (P : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s 0) := by
      simpa only [show (2 : ℝ) ^ 2 / 4 = 1 by norm_num] using hparab 2
    have h21_cl : (![2, 1] : Fin 2 → ℝ) ∈
        closure (maxSignInvariantCell (P : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (1 / 2))) :=
      hsub h21_mem
    -- On `S({p}, (0, 1/2))`, `x₀² + x₁² - 1` is continuous and nowhere zero, hence stays `< 0`.
    have hdisk : maxSignInvariantCell (P : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (1 / 2)) ⊆
        {z : Fin 2 → ℝ | z 0 ^ 2 + z 1 ^ 2 ≤ 1} := by
      have hne0 : ∀ z ∈ maxSignInvariantCell (P : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (1 / 2)),
          z 0 ^ 2 + z 1 ^ 2 - 1 ≠ 0 := by
        intro z hz hzero
        have hsign := mem_signClass.1
          (maxSignInvariantCell_subset_signClass (P : Set _)
            (Fin.snoc (α := fun _ ↦ ℝ) s (1 / 2)) hz) p (Finset.mem_singleton_self p)
        have hpz : evalRat z p = 0 := by rw [heval, hzero, mul_zero]
        have hp_mid : evalRat (Fin.snoc (α := fun _ ↦ ℝ) s (1 / 2)) p = -(3 / 2 : ℝ) := by
          rw [heval, snoc1_zero, snoc1_one]
          simp only [s]
          norm_num
        rw [hpz, hp_mid, sign_eq_zero_iff.2 rfl, sign_eq_neg_one_iff.2 (by norm_num)] at hsign
        exact absurd hsign (by decide)
      have hcont : ContinuousOn (fun z : Fin 2 → ℝ ↦ z 0 ^ 2 + z 1 ^ 2 - 1)
          (maxSignInvariantCell (P : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (1 / 2))) :=
        ((((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)).sub continuous_const)
          |>.continuousOn
      have hinv_disk : TauCeti.SignInvariant (fun z : Fin 2 → ℝ ↦ z 0 ^ 2 + z 1 ^ 2 - 1)
          (maxSignInvariantCell (P : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (1 / 2))) :=
        (isCell_maxSignInvariantCell (P : Set _)
          (Fin.snoc (α := fun _ ↦ ℝ) s (1 / 2))).isPreconnected.signInvariant hcont hne0
      intro z hz
      have hsz := TauCeti.signInvariant_def.1 hinv_disk z hz _ (mem_maxSignInvariantCell_self _ _)
      have hmid_neg : (Fin.snoc (α := fun _ ↦ ℝ) s (1 / 2)) 0 ^ 2 +
          (Fin.snoc (α := fun _ ↦ ℝ) s (1 / 2)) 1 ^ 2 - 1 < 0 := by
        rw [snoc1_zero, snoc1_one]
        simp only [s]
        norm_num
      have hz_neg : z 0 ^ 2 + z 1 ^ 2 - 1 < 0 :=
        sign_eq_neg_one_iff.1 (hsz.trans (sign_eq_neg_one_iff.2 hmid_neg))
      change z 0 ^ 2 + z 1 ^ 2 ≤ 1
      linarith
    have hcl_disk : closure (maxSignInvariantCell (P : Set _)
        (Fin.snoc (α := fun _ ↦ ℝ) s (1 / 2))) ⊆
        {z : Fin 2 → ℝ | z 0 ^ 2 + z 1 ^ 2 ≤ 1} :=
      closure_minimal hdisk
        (isClosed_le (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2))
          continuous_const)
    have h21_le : (2 : ℝ) ^ 2 + 1 ^ 2 ≤ 1 := hcl_disk h21_cl
    norm_num at h21_le

end Papers.arxiv_2306_16757
