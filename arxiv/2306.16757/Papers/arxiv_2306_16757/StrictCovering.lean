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
  (`isUnsat_flaggedCell_propagation`, `isUnsat_flaggedCell_propagation_of_dim_le_one`,
  `isUnsat_flaggedCell_propagation_uniform`, `main.tex:597`);
* **Formalization-note witnesses** (provided in `Papers.arxiv_2306_16757.Witnesses`):
  `exists_isCoveringProjOperator_not_calc_ext`, `exists_boundary_cell_not_subset_closure`, and
  `exists_mixed_flaggedCell_not_unsat`.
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

theorem collinsCoveringProj_eq {m k : ℕ} [DecidableEq (MvPolynomial (Fin (m + 1)) ℚ)]
    (P : Fin k → Finset (MvPolynomial (Fin (m + 1)) ℚ)) :
    collinsCoveringProj P = (lastVarFamily (Finset.univ.biUnion P)).collinsProjection := by
  classical
  simp only [collinsCoveringProj, collinsProj]
  congr 2
  ext f
  simp [Finset.mem_biUnion]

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

theorem mem_lastVarFamily_iff {m : ℕ} {F : Finset (MvPolynomial (Fin (m + 1)) ℚ)}
    {u : Polynomial (MvPolynomial (Fin m) ℚ)} :
    u ∈ lastVarFamily F ↔ ∃ f ∈ F, MvPolynomial.finSuccEquiv' ℚ (Fin.last m) f = u := by
  classical
  exact Finset.mem_image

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

private theorem sectionSet_subset_closure_sectorSet_castSucc {X : Type*} [TopologicalSpace X]
    {count : ℕ} {θ : Fin count → X → ℝ} (hmono : ∀ x, StrictMono fun i ↦ θ i x)
    (r : Fin count) :
    TauCeti.sectionSet θ r ⊆ closure (TauCeti.sectorSet θ r.castSucc) := by
  rintro ⟨x, t⟩ ht
  rw [TauCeti.mem_sectionSet] at ht
  dsimp only at ht
  subst ht
  have hgap : ∃ d > 0,
      ∀ ε, 0 < ε → ε < d → (x, θ r x - ε) ∈ TauCeti.sectorSet θ r.castSucc := by
    by_cases hpos : 0 < r.val
    · let r' : Fin count := ⟨r.val - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hpos zero_lt_one) r.isLt.le⟩
      refine ⟨θ r x - θ r' x, sub_pos.2 (hmono x (Nat.sub_lt hpos zero_lt_one)),
        fun ε hε hεd ↦ ?_⟩
      rw [TauCeti.mem_sectorSet_iff_of_monotone (fun y ↦ (hmono y).monotone)]
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · have hir' : i = r' := Fin.ext (by
          have hval : i.val + 1 = r.val := by
            simpa only [Fin.val_succ, Fin.val_castSucc] using congrArg Fin.val hi
          change i.val = r.val - 1
          omega)
        subst hir'
        linarith
      · have hir : i = r := Fin.castSucc_inj.1 hi
        subst hir
        linarith
    · refine ⟨1, zero_lt_one, fun ε hε _ ↦ ?_⟩
      rw [TauCeti.mem_sectorSet_iff_of_monotone (fun y ↦ (hmono y).monotone)]
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · exfalso
        have hval : i.val + 1 = r.val := by
          simpa only [Fin.val_succ, Fin.val_castSucc] using congrArg Fin.val hi
        omega
      · have hir : i = r := Fin.castSucc_inj.1 hi
        subst hir
        linarith
  obtain ⟨d, hd, hmem⟩ := hgap
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (x, θ r x - d / ((n : ℝ) + 2)))
      Filter.atTop (𝓝 (x, θ r x)) := by
    refine tendsto_const_nhds.prodMk_nhds ?_
    have hzero : Filter.Tendsto (fun n : ℕ ↦ d / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) := by
      have h1 := tendsto_const_nhds (x := d) |>.mul
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1))
      simpa only [Function.comp_def, mul_zero, mul_one_div, Nat.cast_add, Nat.cast_one,
        add_assoc, one_add_one_eq_two] using h1
    simpa only [sub_zero] using tendsto_const_nhds.sub hzero
  refine mem_closure_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦ hmem _ ?_ ?_)
  · positivity
  · have h2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact div_lt_self hd h2

private lemma mem_section_or_sector_of_mem_cylinderSet {m : ℕ}
    {F : Finset (MvPolynomial (Fin (m + 1)) ℚ)} {C : Set (Fin m → ℝ)}
    (D : TauCeti.Delineation fun (p : lastVarFamily F) (x : C) ↦
      p.1.map (MvPolynomial.eval₂Hom (Rat.castHom ℝ) x.1))
    {z : Fin (m + 1) → ℝ} (hz : z ∈ cylinderSet C) :
    ∃ p : C × ℝ, snocCyl C p = z ∧
      ((∃ r : Fin D.count, p ∈ TauCeti.sectionSet D.root r) ∨
        ∃ q : Fin (D.count + 1), p ∈ TauCeti.sectorSet D.root q) := by
  let x : C := ⟨Fin.init z, mem_cylinderSet.1 hz⟩
  let t : ℝ := z (Fin.last m)
  have hpart : (x, t) ∈ (⋃ r, TauCeti.sectionSet D.root r) ∪
      ⋃ q, TauCeti.sectorSet D.root q := by
    rw [TauCeti.iUnion_sectionSet_union_iUnion_sectorSet fun y ↦ (D.strictMono_root y).monotone]
    exact mem_univ _
  refine ⟨(x, t), Fin.snoc_init_self z, ?_⟩
  rcases hpart with hsec | hsect
  · exact Or.inl (mem_iUnion.1 hsec)
  · exact Or.inr (mem_iUnion.1 hsect)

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
  obtain ⟨p, hzt, ⟨r, hr⟩ | ⟨q, hq⟩⟩ := mem_section_or_sector_of_mem_cylinderSet D hz
  · set E := snocCyl C '' TauCeti.sectionSet D.root r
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
    exact mem_iUnion.2 ⟨j, hsub ⟨p, hr, hzt⟩⟩
  · set E := snocCyl C '' TauCeti.sectorSet D.root q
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
    exact mem_iUnion.2 ⟨j, hsub ⟨p, hq, hzt⟩⟩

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
  obtain ⟨p, hzt, ⟨r, hr⟩ | ⟨q, hq⟩⟩ := mem_section_or_sector_of_mem_cylinderSet D hz
  · obtain ⟨j, hj⟩ := hsector r.succ
    have hz_cl : z ∈ closure (snocCyl C '' TauCeti.sectorSet D.root r.succ) := by
      rw [← hzt]
      exact image_closure_subset_closure_image (continuous_snocCyl C)
        ⟨p, sectionSet_subset_closure_sectorSet_succ D.strictMono_root r hr, rfl⟩
    exact mem_iUnion.2 ⟨j, closure_mono hj hz_cl⟩
  · obtain ⟨j, hj⟩ := hsector q
    exact mem_iUnion.2 ⟨j, subset_closure (hj ⟨p, hq, hzt⟩)⟩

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

theorem flaggedCell_false {i : ℕ} (P : Finset (MvPolynomial (Fin i) ℚ))
    (z : Fin i → ℝ) : flaggedCell false P z = maxSignInvariantCell (P : Set _) z := by
  simp only [flaggedCell, Bool.false_eq_true, ↓reduceIte]

theorem flaggedCell_true {i : ℕ} (P : Finset (MvPolynomial (Fin i) ℚ))
    (z : Fin i → ℝ) : flaggedCell true P z = closure (maxSignInvariantCell (P : Set _) z) := by
  simp only [flaggedCell, ↓reduceIte]

private theorem flaggedCell_subset_closure {i : ℕ} (closed : Bool)
    (P : Finset (MvPolynomial (Fin i) ℚ)) (z : Fin i → ℝ) :
    flaggedCell closed P z ⊆ closure (maxSignInvariantCell (P : Set _) z) := by
  cases closed
  · exact subset_closure
  · exact Subset.rfl

private theorem isOpen_or_eq_singleton_maxSignInvariantCell_of_le_one {m : ℕ} (hm : m ≤ 1)
    (Q : Finset (MvPolynomial (Fin m) ℚ)) (s : Fin m → ℝ) :
    IsOpen (maxSignInvariantCell (Q : Set _) s) ∨
      maxSignInvariantCell (Q : Set _) s = {s} := by
  cases m with
  | zero =>
    right
    ext x
    simp only [mem_singleton_iff, Subsingleton.elim x s, mem_maxSignInvariantCell_self]
  | succ m' =>
    have hm' : m' = 0 := by omega
    subst hm'
    by_cases hroot : ∃ q ∈ Q, evalRat s q = 0 ∧ q ≠ 0
    · right
      rcases hroot with ⟨q, hqQ, hsq, hq0⟩
      let ev0 : MvPolynomial (Fin 0) ℚ →+* ℚ := MvPolynomial.eval₂Hom (RingHom.id ℚ) Fin.elim0
      have hev0_inj : Function.Injective ev0 := by
        have hsurj : ∀ u : MvPolynomial (Fin 0) ℚ, C (ev0 u) = u := by
          intro u
          induction u using MvPolynomial.induction_on with
          | C r => simp [ev0]
          | add u v hu hv => simp [map_add, hu, hv]
          | mul_X _ i _ => exact Fin.elim0 i
        intro a b hab
        rw [← hsurj a, ← hsurj b, hab]
      let p : Polynomial ℝ :=
        ((MvPolynomial.finSuccEquiv' ℚ (Fin.last 0) q).map ev0).map (Rat.castHom ℝ)
      have hp0 : p ≠ 0 := by
        have h1 : MvPolynomial.finSuccEquiv' ℚ (Fin.last 0) q ≠ 0 :=
          fun h ↦ hq0 ((MvPolynomial.finSuccEquiv' ℚ (Fin.last 0)).injective
            (h.trans (map_zero _).symm))
        have h2 : (MvPolynomial.finSuccEquiv' ℚ (Fin.last 0) q).map ev0 ≠ 0 :=
          mt (Polynomial.map_eq_zero_iff hev0_inj).1 h1
        exact mt (Polynomial.map_eq_zero_iff Rat.cast_injective).1 h2
      have heval_eq (x : Fin 1 → ℝ) (f : MvPolynomial (Fin 1) ℚ) :
          (((MvPolynomial.finSuccEquiv' ℚ (Fin.last 0) f).map ev0).map
            (Rat.castHom ℝ)).eval (x 0) = evalRat x f := by
        rw [Polynomial.map_map]
        have hcomp : (Rat.castHom ℝ).comp ev0 = MvPolynomial.eval₂Hom (Rat.castHom ℝ) Fin.elim0 :=
          MvPolynomial.ringHom_ext (fun _ ↦ by simp [ev0]) (fun i ↦ Fin.elim0 i)
        have hsnoc : Fin.snoc (α := fun _ ↦ ℝ) Fin.elim0 (x 0) = x := by
          funext i
          rw [Fin.fin_one_eq_zero i]
          rfl
        rw [hcomp, eval_lastVar_eq_evalRat, hsnoc]
      set C := maxSignInvariantCell (Q : Set _) s
      let T : Set ℝ := (fun x : Fin 1 → ℝ ↦ x 0) '' C
      have hT_fin : T.Finite := by
        refine p.roots.toFinset.finite_toSet.subset ?_
        rintro _ ⟨x, hxC, rfl⟩
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp0,
          Polynomial.IsRoot.def, heval_eq]
        have hsign :=
          mem_signClass.1 (maxSignInvariantCell_subset_signClass (Q : Set _) s hxC) q hqQ
        rw [hsq, sign_zero] at hsign
        exact sign_eq_zero_iff.1 hsign
      have hT_conn : IsPreconnected T :=
        (isCell_maxSignInvariantCell (Q : Set _) s).isPreconnected.image _
          (continuous_apply 0).continuousOn
      have hT_sub : ∀ t ∈ T, t = s 0 := by
        intro t ht
        by_contra hne
        have hs0T : s 0 ∈ T := ⟨s, mem_maxSignInvariantCell_self _ _, rfl⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · obtain ⟨c, hc⟩ := ((Ioo_infinite hlt).sdiff hT_fin).nonempty
          have hdisj := hT_conn (Iio c) (Ioi c) isOpen_Iio isOpen_Ioi
            (fun y hy ↦ by
              rcases lt_trichotomy y c with h1 | rfl | h3
              · exact Or.inl h1
              · exact absurd hy hc.2
              · exact Or.inr h3)
            ⟨t, ht, hc.1.1⟩ ⟨s 0, hs0T, hc.1.2⟩
          rcases hdisj with ⟨y, -, hy1, hy2⟩
          exact lt_asymm hy1 hy2
        · obtain ⟨c, hc⟩ := ((Ioo_infinite hgt).sdiff hT_fin).nonempty
          have hdisj := hT_conn (Iio c) (Ioi c) isOpen_Iio isOpen_Ioi
            (fun y hy ↦ by
              rcases lt_trichotomy y c with h1 | rfl | h3
              · exact Or.inl h1
              · exact absurd hy hc.2
              · exact Or.inr h3)
            ⟨s 0, hs0T, hc.1.1⟩ ⟨t, ht, hc.1.2⟩
          rcases hdisj with ⟨y, -, hy1, hy2⟩
          exact lt_asymm hy1 hy2
      ext x
      simp only [mem_singleton_iff]
      constructor
      · intro hx
        funext i
        have hi : i = 0 := Fin.fin_one_eq_zero i
        subst hi
        exact hT_sub (x 0) ⟨x, hx, rfl⟩
      · rintro rfl
        exact mem_maxSignInvariantCell_self _ _
    · left
      push Not at hroot
      set C := maxSignInvariantCell (Q : Set _) s
      rw [isOpen_iff_forall_mem_open]
      intro y hyC
      have hnhds : ∀ q ∈ Q,
          {x : Fin 1 → ℝ | SignType.sign (evalRat x q) = SignType.sign (evalRat s q)} ∈ 𝓝 y := by
        intro q hqQ
        by_cases hq0 : q = 0
        · subst hq0
          simp only [evalRat_zero, sign_zero, ofPred_true]
          exact Filter.univ_mem
        · have hne0 : evalRat s q ≠ 0 := mt (hroot q hqQ) hq0
          have hyq : SignType.sign (evalRat y q) = SignType.sign (evalRat s q) :=
            mem_signClass.1 (maxSignInvariantCell_subset_signClass (Q : Set _) s hyC) q hqQ
          rcases lt_or_gt_of_ne hne0 with hlt | hgt
          · have hylt : evalRat y q < 0 :=
              sign_eq_neg_one_iff.1 (hyq.trans (sign_eq_neg_one_iff.2 hlt))
            have heq : {x : Fin 1 → ℝ |
                SignType.sign (evalRat x q) = SignType.sign (evalRat s q)} =
                {x : Fin 1 → ℝ | evalRat x q < 0} := by
              ext x
              rw [mem_ofPred_eq, mem_ofPred_eq, sign_eq_neg_one_iff.2 hlt, sign_eq_neg_one_iff]
            rw [heq]
            exact (isOpen_lt (continuous_evalRat q) continuous_const).mem_nhds hylt
          · have hygt : 0 < evalRat y q :=
              sign_eq_one_iff.1 (hyq.trans (sign_eq_one_iff.2 hgt))
            have heq : {x : Fin 1 → ℝ |
                SignType.sign (evalRat x q) = SignType.sign (evalRat s q)} =
                {x : Fin 1 → ℝ | 0 < evalRat x q} := by
              ext x
              rw [mem_ofPred_eq, mem_ofPred_eq, sign_eq_one_iff.2 hgt, sign_eq_one_iff]
            rw [heq]
            exact (isOpen_lt continuous_const (continuous_evalRat q)).mem_nhds hygt
      have hsc_nhds : signClass (Q : Set _) s ∈ 𝓝 y := by
        have heq : signClass (Q : Set _) s =
            ⋂ q ∈ Q,
              {x : Fin 1 → ℝ | SignType.sign (evalRat x q) = SignType.sign (evalRat s q)} := by
          ext x
          simp only [mem_signClass, mem_iInter, Finset.mem_coe, mem_ofPred_eq]
        rw [heq]
        exact (Filter.biInter_finset_mem Q).2 hnhds
      have hpre_nhds : (fun t : ℝ ↦ (![t] : Fin 1 → ℝ)) ⁻¹' signClass (Q : Set _) s ∈ 𝓝 (y 0) := by
        have hcont : Continuous (fun t : ℝ ↦ (![t] : Fin 1 → ℝ)) :=
          continuous_pi fun i ↦ by rw [Fin.fin_one_eq_zero i]; exact continuous_id
        have hy0 : (![y 0] : Fin 1 → ℝ) = y := by
          funext i
          rw [Fin.fin_one_eq_zero i]
          rfl
        exact hcont.continuousAt.preimage_mem_nhds (hy0.symm ▸ hsc_nhds)
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hpre_nhds
      let B : Set (Fin 1 → ℝ) := (fun t : ℝ ↦ (![t] : Fin 1 → ℝ)) '' Metric.ball (y 0) δ
      have hB_open : IsOpen B := by
        have heqB : B = {x : Fin 1 → ℝ | dist (x 0) (y 0) < δ} := by
          ext x
          simp only [B, mem_image, Metric.mem_ball, mem_ofPred_eq]
          constructor
          · rintro ⟨t, ht, rfl⟩
            exact ht
          · intro hx
            exact ⟨x 0, hx, by funext i; rw [Fin.fin_one_eq_zero i]; rfl⟩
        rw [heqB]
        exact isOpen_lt ((continuous_apply 0).dist continuous_const) continuous_const
      have hB_cell : IsCell B :=
        isCell_of_isConnected
          ((convex_ball (y 0) δ).isConnected (Metric.nonempty_ball.2 hδ) |>.image
            _ (continuous_pi fun i ↦ by
              rw [Fin.fin_one_eq_zero i]; exact continuous_id).continuousOn)
      have hB_sub : B ⊆ signClass (Q : Set _) s := by
        rintro _ ⟨t, ht, rfl⟩
        exact hball ht
      have hB_inv : IsSignInvariantFor (Q : Set _) B := by
        rw [isSignInvariantFor_iff]
        intro q hq
        refine TauCeti.signInvariant_def.2 fun x hx x' hx' ↦ ?_
        exact (mem_signClass.1 (hB_sub hx) q hq).trans (mem_signClass.1 (hB_sub hx') q hq).symm
      have hyB : y ∈ B :=
        ⟨y 0, Metric.mem_ball_self hδ, by funext i; rw [Fin.fin_one_eq_zero i]; rfl⟩
      exact ⟨B, subset_maxSignInvariantCell_of_inter hB_cell hB_inv ⟨y, hyB, hyC⟩, hB_open, hyB⟩

/-- **Mixed open/closed covering extension for delineating projections.**
If `proj` delineates `⋃ j, P j` over `C = S(proj(P, s, s'), s)` and either `C` is open or
`C = {s}`, then any mixed covering of `{s} × ℝ` by `flaggedCell (closed j) (P j) (s, s' j)`
extends to the entire cylinder `C × ℝ`. -/
theorem cylinderSet_subset_iUnion_flaggedCell_of_isDelineatingProjOperator
    {proj : ∀ {m k : ℕ}, (Fin k → Finset (MvPolynomial (Fin (m + 1)) ℚ)) →
      (Fin m → ℝ) → (Fin k → ℝ) → Finset (MvPolynomial (Fin m) ℚ)}
    (hdelin : IsDelineatingProjOperator proj)
    {m k : ℕ} (P : Fin k → Finset (MvPolynomial (Fin (m + 1)) ℚ))
    (s : Fin m → ℝ) (s' : Fin k → ℝ) (closed : Fin k → Bool)
    (hcov : cylinderSet ({s} : Set (Fin m → ℝ)) ⊆
      ⋃ j, flaggedCell (closed j) (P j) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j)))
    (hopen : IsOpen (maxSignInvariantCell (proj P s s' : Set _) s) ∨
      maxSignInvariantCell (proj P s s' : Set _) s = {s}) :
    cylinderSet (maxSignInvariantCell (proj P s s' : Set _) s) ⊆
      ⋃ j, flaggedCell (closed j) (P j) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j)) := by
  classical
  rcases hopen with hC_open | hC_sing
  · set C := maxSignInvariantCell (proj P s s' : Set _) s
    set F := Finset.univ.biUnion P
    obtain ⟨D⟩ := hdelin P s s'
    have hsC : s ∈ C := mem_maxSignInvariantCell_self _ s
    have hC : IsCell C := isCell_maxSignInvariantCell _ s
    have hPF (j : Fin k) : P j ⊆ F := Finset.subset_biUnion_of_mem P (Finset.mem_univ j)
    have hsector : ∀ q : Fin (D.count + 1),
        ∃ j : Fin k, snocCyl C '' TauCeti.sectorSet D.root q ⊆
          flaggedCell (closed j) (P j) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j)) := by
      intro q
      obtain ⟨g, -, hg⟩ :=
        TauCeti.exists_continuous_forall_mem_sectorSet D.continuous_root D.strictMono_root q
      have hpt_cov : Fin.snoc (α := fun _ ↦ ℝ) s (g ⟨s, hsC⟩) ∈
          ⋃ j, flaggedCell (closed j) (P j) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j)) :=
        hcov (by simp only [snoc_mem_cylinderSet, mem_singleton_iff])
      rcases mem_iUnion.1 hpt_cov with ⟨j, hj⟩
      have hj_cl : Fin.snoc (α := fun _ ↦ ℝ) s (g ⟨s, hsC⟩) ∈
          closure (maxSignInvariantCell (P j : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j))) :=
        flaggedCell_subset_closure (closed j) (P j) _ hj
      have hj_mem : Fin.snoc (α := fun _ ↦ ℝ) s (g ⟨s, hsC⟩) ∈
          maxSignInvariantCell (P j : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j)) :=
        mem_maxSignInvariantCell_of_sector_mem_closure D (hg ⟨s, hsC⟩) (hPF j) hj_cl
      have hsub : snocCyl C '' TauCeti.sectorSet D.root q ⊆
          maxSignInvariantCell (P j : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j)) :=
        subset_maxSignInvariantCell_of_inter (isCell_image_sectorSet hC D q)
          ((isSignInvariantFor_image_sectorSet D q).anti (Finset.coe_subset.2 (hPF j)))
          ⟨_, ⟨(⟨s, hsC⟩, g ⟨s, hsC⟩), hg ⟨s, hsC⟩, rfl⟩, hj_mem⟩
      refine ⟨j, ?_⟩
      cases hcj : closed j
      · rw [flaggedCell_false]
        exact hsub
      · rw [flaggedCell_true]
        exact hsub.trans subset_closure
    have hsection : ∀ r : Fin D.count,
        ∃ j : Fin k, snocCyl C '' TauCeti.sectionSet D.root r ⊆
          flaggedCell (closed j) (P j) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j)) := by
      intro r
      have hpt_cov : Fin.snoc (α := fun _ ↦ ℝ) s (D.root r ⟨s, hsC⟩) ∈
          ⋃ j, flaggedCell (closed j) (P j) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j)) :=
        hcov (by simp only [snoc_mem_cylinderSet, mem_singleton_iff])
      rcases mem_iUnion.1 hpt_cov with ⟨j, hj⟩
      cases hcj : closed j
      · rw [hcj, flaggedCell_false] at hj
        have hpt_E : Fin.snoc (α := fun _ ↦ ℝ) s (D.root r ⟨s, hsC⟩) ∈
            snocCyl C '' TauCeti.sectionSet D.root r :=
          ⟨(⟨s, hsC⟩, D.root r ⟨s, hsC⟩), TauCeti.mem_sectionSet.2 rfl, rfl⟩
        refine ⟨j, ?_⟩
        rw [hcj, flaggedCell_false]
        exact subset_maxSignInvariantCell_of_inter (isCell_image_sectionSet hC D r)
          ((isSignInvariantFor_image_sectionSet D r).anti (Finset.coe_subset.2 (hPF j)))
          ⟨_, hpt_E, hj⟩
      · rw [hcj, flaggedCell_true] at hj
        let V : Set (C × ℝ) :=
          {z | (∀ i : Fin D.count, i < r → D.root i z.1 < z.2) ∧
            ∀ i : Fin D.count, r < i → z.2 < D.root i z.1}
        have hV_open : IsOpen V := by
          have h1 : IsOpen {z : C × ℝ | ∀ i : Fin D.count, i < r → D.root i z.1 < z.2} := by
            have heq : {z : C × ℝ | ∀ i : Fin D.count, i < r → D.root i z.1 < z.2} =
                ⋂ i : {i : Fin D.count // i < r}, {z : C × ℝ | D.root i.1 z.1 < z.2} := by
              ext z; simp
            rw [heq]
            exact isOpen_iInter_of_finite fun i ↦
              isOpen_lt ((D.continuous_root i.1).comp continuous_fst) continuous_snd
          have h2 : IsOpen {z : C × ℝ | ∀ i : Fin D.count, r < i → z.2 < D.root i z.1} := by
            have heq : {z : C × ℝ | ∀ i : Fin D.count, r < i → z.2 < D.root i z.1} =
                ⋂ i : {i : Fin D.count // r < i}, {z : C × ℝ | z.2 < D.root i.1 z.1} := by
              ext z; simp
            rw [heq]
            exact isOpen_iInter_of_finite fun i ↦
              isOpen_lt continuous_snd ((D.continuous_root i.1).comp continuous_fst)
          exact h1.inter h2
        have hsnoc_open : IsOpenMap (snocCyl C) := by
          let e : ((Fin m → ℝ) × ℝ) ≃ₜ (Fin (m + 1) → ℝ) :=
            { toFun := fun p ↦ Fin.snoc (α := fun _ ↦ ℝ) p.1 p.2
              invFun := fun z ↦ (Fin.init z, z (Fin.last m))
              left_inv := fun p ↦ Prod.ext
                (Fin.init_snoc (α := fun _ ↦ ℝ) p.2 p.1)
                (Fin.snoc_last (α := fun _ ↦ ℝ) p.2 p.1)
              right_inv := fun z ↦ Fin.snoc_init_self z
              continuous_toFun := continuous_finSnoc
              continuous_invFun :=
                (continuous_pi fun i ↦ continuous_apply i.castSucc).prodMk
                  (continuous_apply (Fin.last m)) }
          have hcomp : snocCyl C = e ∘ Prod.map Subtype.val id := rfl
          rw [hcomp]
          exact e.isOpenMap.comp
            (hC_open.isOpenEmbedding_subtypeVal.isOpenMap.prodMap IsOpenMap.id)
        have hU_open : IsOpen (snocCyl C '' V) := hsnoc_open _ hV_open
        have hs_in_V : (⟨s, hsC⟩, D.root r ⟨s, hsC⟩) ∈ V :=
          ⟨fun _ hi ↦ D.strictMono_root _ hi, fun _ hi ↦ D.strictMono_root _ hi⟩
        have hs_in_U : Fin.snoc (α := fun _ ↦ ℝ) s (D.root r ⟨s, hsC⟩) ∈ snocCyl C '' V :=
          ⟨_, hs_in_V, rfl⟩
        obtain ⟨w, hwU, hwS⟩ := mem_closure_iff.1 hj (snocCyl C '' V) hU_open hs_in_U
        rcases hwU with ⟨⟨x₀, t₀⟩, ht₀V, rfl⟩
        refine ⟨j, ?_⟩
        rw [hcj, flaggedCell_true]
        rcases lt_trichotomy t₀ (D.root r x₀) with hlt | heq | hgt
        · have hmem_sec : (x₀, t₀) ∈ TauCeti.sectorSet D.root r.castSucc := by
            rw [TauCeti.mem_sectorSet]
            refine ⟨fun i hi ↦ ht₀V.1 i (Fin.castSucc_lt_castSucc_iff.1 hi), fun i hi ↦ ?_⟩
            rcases eq_or_lt_of_le (Fin.castSucc_le_castSucc_iff.1 hi) with rfl | hri
            · exact hlt
            · exact lt_trans hlt (D.strictMono_root x₀ hri)
          have hsub_sec : snocCyl C '' TauCeti.sectorSet D.root r.castSucc ⊆
              maxSignInvariantCell (P j : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j)) :=
            subset_maxSignInvariantCell_of_inter (isCell_image_sectorSet hC D r.castSucc)
              ((isSignInvariantFor_image_sectorSet D r.castSucc).anti (Finset.coe_subset.2 (hPF j)))
              ⟨_, ⟨(x₀, t₀), hmem_sec, rfl⟩, hwS⟩
          exact (image_mono
              (sectionSet_subset_closure_sectorSet_castSucc D.strictMono_root r)).trans
            ((image_closure_subset_closure_image (continuous_snocCyl C)).trans
              (closure_mono hsub_sec))
        · have hmem_sec : (x₀, t₀) ∈ TauCeti.sectionSet D.root r :=
            TauCeti.mem_sectionSet.2 heq.symm
          have hsub_sec : snocCyl C '' TauCeti.sectionSet D.root r ⊆
              maxSignInvariantCell (P j : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j)) :=
            subset_maxSignInvariantCell_of_inter (isCell_image_sectionSet hC D r)
              ((isSignInvariantFor_image_sectionSet D r).anti (Finset.coe_subset.2 (hPF j)))
              ⟨_, ⟨(x₀, t₀), hmem_sec, rfl⟩, hwS⟩
          exact hsub_sec.trans subset_closure
        · have hmem_sec : (x₀, t₀) ∈ TauCeti.sectorSet D.root r.succ := by
            rw [TauCeti.mem_sectorSet]
            refine ⟨fun i hi ↦ ?_, fun i hi ↦ ht₀V.2 i hi⟩
            have hle : i ≤ r := Nat.le_of_lt_succ hi
            rcases eq_or_lt_of_le hle with rfl | hir
            · exact hgt
            · exact lt_trans (D.strictMono_root x₀ hir) hgt
          have hsub_sec : snocCyl C '' TauCeti.sectorSet D.root r.succ ⊆
              maxSignInvariantCell (P j : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j)) :=
            subset_maxSignInvariantCell_of_inter (isCell_image_sectorSet hC D r.succ)
              ((isSignInvariantFor_image_sectorSet D r.succ).anti (Finset.coe_subset.2 (hPF j)))
              ⟨_, ⟨(x₀, t₀), hmem_sec, rfl⟩, hwS⟩
          exact (image_mono (sectionSet_subset_closure_sectorSet_succ D.strictMono_root r)).trans
            ((image_closure_subset_closure_image (continuous_snocCyl C)).trans
              (closure_mono hsub_sec))
    intro z hz
    obtain ⟨p, hzt, ⟨r, hr⟩ | ⟨q, hq⟩⟩ := mem_section_or_sector_of_mem_cylinderSet D hz
    · obtain ⟨j, hj⟩ := hsection r
      exact mem_iUnion.2 ⟨j, hj ⟨p, hr, hzt⟩⟩
    · obtain ⟨j, hj⟩ := hsector q
      exact mem_iUnion.2 ⟨j, hj ⟨p, hq, hzt⟩⟩
  · rw [hC_sing]
    exact hcov

/-- **Algorithmic flag propagation rule (`main.tex:597`).**
Given parent flags `closed : Fin k → Bool` whose flagged cells
`flaggedCell (closed j) (P j) (s, s' j)` cover `{s} × ℝ` and are UNSAT for `φ`, the derived base
cell `flaggedCell (decide (∀ j, closed j = true)) (collinsCoveringProj P) s` is UNSAT for `φ`
whenever either:
* all parent flags agree (`∀ j, closed j = false` via Theorem 1, or `∀ j, closed j = true` via
  Theorem 3); or
* the base cell `S(collinsCoveringProj P, s)` is open or `{s}` (which holds unconditionally for
  `m ≤ 1` in `isUnsat_flaggedCell_propagation_of_dim_le_one`, covering mixed open/closed families
  such as Appendix A).

As shown by `exists_mixed_flaggedCell_not_unsat`, mixed flag propagation can fail for `m ≥ 2` on
lower-dimensional base cells. -/
theorem isUnsat_flaggedCell_propagation {n m k : ℕ} (hi : m + 1 ≤ n) (φ : Formula n)
    (P : Fin k → Finset (MvPolynomial (Fin (m + 1)) ℚ))
    (s : Fin m → ℝ) (s' : Fin k → ℝ) (closed : Fin k → Bool)
    (hcov : cylinderSet ({s} : Set (Fin m → ℝ)) ⊆
      ⋃ j, flaggedCell (closed j) (P j) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j)))
    (hunsat : ∀ j, IsUnsat φ hi
      (flaggedCell (closed j) (P j) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j))))
    (hcase : (∀ j, closed j = false) ∨ (∀ j, closed j = true) ∨
      IsOpen (maxSignInvariantCell (collinsCoveringProj P : Set _) s) ∨
      maxSignInvariantCell (collinsCoveringProj P : Set _) s = {s}) :
    IsUnsat φ (Nat.le_of_succ_le hi)
      (flaggedCell (decide (∀ j, closed j = true)) (collinsCoveringProj P) s) := by
  by_cases hall : ∀ j, closed j = true
  · have hdec : decide (∀ l, closed l = true) = true := decide_eq_true hall
    simp only [flaggedCell, hdec, ite_true]
    refine calc_ext_unsat hi φ P s s' ?_ fun j ↦ ?_
    · simpa only [flaggedCell, hall, ite_true] using hcov
    · have hj := hunsat j
      simp only [flaggedCell, hall j, ite_true] at hj
      exact hj
  · have hdec : decide (∀ l, closed l = true) = false := decide_eq_false hall
    simp only [flaggedCell, hdec, Bool.false_eq_true, ↓reduceIte]
    rcases hcase with hfalse | htrue | hopen | hsing
    · refine calc_unsat hi φ P s s' ?_ fun j ↦ ?_
      · simpa only [flaggedCell, hfalse, Bool.false_eq_true, ↓reduceIte] using hcov
      · have hj := hunsat j
        simpa only [flaggedCell, hfalse j, Bool.false_eq_true, ↓reduceIte] using hj
    · exact absurd htrue hall
    · have hbase := cylinderSet_subset_iUnion_flaggedCell_of_isDelineatingProjOperator
        isDelineatingProjOperator_collinsCoveringProj P s s' closed hcov (Or.inl hopen)
      exact ((isUnsat_iUnion hunsat).mono hbase).of_cylinderSet
    · have hbase := cylinderSet_subset_iUnion_flaggedCell_of_isDelineatingProjOperator
        isDelineatingProjOperator_collinsCoveringProj P s s' closed hcov (Or.inr hsing)
      exact ((isUnsat_iUnion hunsat).mono hbase).of_cylinderSet

/-- **Unconditional mixed-flag propagation in base dimension `m ≤ 1`.**
In dimensions `n ≤ 2` (or at `m ≤ 1` in any dimension `n`), `S(collinsCoveringProj P, s)` is
always either open or `{s}`, so arbitrary mixed open/closed coverings over `{s} × ℝ` propagate
UNSAT unconditionally without uniform-flag restrictions. -/
theorem isUnsat_flaggedCell_propagation_of_dim_le_one {n m k : ℕ} (hi : m + 1 ≤ n)
    (hm : m ≤ 1) (φ : Formula n) (P : Fin k → Finset (MvPolynomial (Fin (m + 1)) ℚ))
    (s : Fin m → ℝ) (s' : Fin k → ℝ) (closed : Fin k → Bool)
    (hcov : cylinderSet ({s} : Set (Fin m → ℝ)) ⊆
      ⋃ j, flaggedCell (closed j) (P j) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j)))
    (hunsat : ∀ j, IsUnsat φ hi
      (flaggedCell (closed j) (P j) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j)))) :
    IsUnsat φ (Nat.le_of_succ_le hi)
      (flaggedCell (decide (∀ j, closed j = true)) (collinsCoveringProj P) s) :=
  isUnsat_flaggedCell_propagation hi φ P s s' closed hcov hunsat
    (Or.inr (Or.inr (isOpen_or_eq_singleton_maxSignInvariantCell_of_le_one hm _ s)))

/-- **Uniform-flag propagation rule (`main.tex:597`).**
When `hcov` is guarded by the uniform flag `decide (∀ l, closed l = true)` (all-closed via
Theorem 3 vs. all-unclosed via Theorem 1), propagation holds unconditionally in every dimension
`m`. -/
theorem isUnsat_flaggedCell_propagation_uniform {n m k : ℕ} (hi : m + 1 ≤ n) (φ : Formula n)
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

end Papers.arxiv_2306_16757
