module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ákos G. Horváth, "The bridge between
   Desargues' and Pappus' theorems", arXiv:2305.08859 (v1), https://arxiv.org/abs/2305.08859v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_08859.Desargues
public import Papers.arxiv_2305_08859.Pappus
public import Papers.arxiv_2305_08859.RealPlane

/-!
# Main Theorem, Implication Diagram, and Real Projective Plane Witnesses

This module assembles Theorem 1 (`\label{thm:main}`, `projectiveplane_DM.tex:99-107`) and the
implication diagram of Ákos G. Horváth, *"The bridge between
Desargues' and Pappus' theorems"* (`arXiv:2305.08859v1`), proves that every coordinate
projective plane `PG₂(K)` over a field `K` (in particular `PG₂(ℝ)`) satisfies Desargues' and
Pappus' theorems and all their specializations, and supplies explicit non-vacuity witnesses
showing that the configuration predicates are jointly inhabited on `PG₂(ℝ)`.

## Main theorems

- `main_theorem`: Theorem 1, combining Propositions `thm:HDimpliesLD`,
  `thm:wLDequivalenttosPP`, `thm:wLDequivalenttoLP`, and `thm:wLDimpliesLDinR`.
- `implications_summary`: complete summary of the synthetic implications verified in the paper
  (matching Figure `fig:implications`).
- `ofField_desarguesForward`, `ofField_desargues`, `ofField_pappus`, `ofField_pappusBrianchon`:
  Desargues' and Pappus' theorems on `PG₂(K)` over any field `K`.
- `nonvacuous_wld_real`, `nonvacuous_spp_real`: explicit concrete non-vacuity witnesses
  in `PG₂(ℝ)`.
-/

public section

namespace Papers.arxiv_2305_08859

open Configuration
open scoped LinearAlgebra.Projectivization

section MainResults

/-- **Theorem 1** (`\label{thm:main}`, `projectiveplane_DM.tex:99-107`):
For every projective plane (plane of incidence) `(P, L)`:
1. Homologue-Desargues implies Little-Desargues (`thm:HDimpliesLD`).
2. Weak Little-Desargues is equivalent to strong perspective Pappus (`thm:wLDequivalenttosPP`).
3. Weak Little-Desargues implies Little-Pappus (`thm:wLDequivalenttoLP`).
4. In the Euclidean model of the real projective plane `PG₂(ℝ)`, Little-Desargues follows from
   weak Little-Desargues (`thm:wLDimpliesLDinR`). -/
theorem main_theorem :
    (∀ (P L : Type*) [Membership P L] [ProjectivePlane P L],
      (HomologueDesargues P L → LittleDesargues P L) ∧
      (WeakLittleDesargues P L ↔ StrongPerspectivePappus P L) ∧
      (WeakLittleDesargues P L → LittlePappus P L)) ∧
    (WeakLittleDesargues (ℙ ℝ (Fin 3 → ℝ)) (ℙ ℝ (Fin 3 → ℝ)) →
      LittleDesargues (ℙ ℝ (Fin 3 → ℝ)) (ℙ ℝ (Fin 3 → ℝ))) :=
  ⟨fun _ _ _ _ ↦ ⟨hd_implies_ld, wld_iff_spp, wld_implies_lp⟩, wld_implies_ld_real⟩

/-- Complete summary of all synthetic configuration implications verified in the paper
(Figure `fig:implications`, Sections 2–4) on an arbitrary projective plane `(P, L)`. -/
theorem implications_summary (P L : Type*) [Membership P L] [ProjectivePlane P L] :
    (DesarguesForward P L ↔ DesarguesConverse P L) ∧
    (Pappus P L ↔ PappusBrianchon P L) ∧
    (HomologueDesargues P L ↔ DesarguesForward P L) ∧
    (HomologueDesargues P L → LittleDesargues P L) ∧
    (LittleDesargues P L ↔ WeakDesargues P L) ∧
    (LittleDesargues P L ↔ CollapsingDesargues P L) ∧
    (LittleDesargues P L → WeakLittleDesargues P L) ∧
    (WeakLittleDesargues P L → ConverseWeakLittleDesargues P L) ∧
    (WeakLittleDesargues P L ↔ StrongPerspectivePappus P L) ∧
    (StrongPerspectivePappus P L → PerspectivePappus P L) ∧
    (WeakLittleDesargues P L → LittlePappus P L) :=
  ⟨desarguesForward_iff_converse,
   pappus_iff_pappusBrianchon,
   hd_iff_desarguesForward,
   hd_implies_ld,
   ld_iff_wd,
   ld_iff_cd,
   ld_implies_wld,
   wld_implies_cwld,
   wld_iff_spp,
   spp_implies_pp,
   wld_implies_lp⟩

end MainResults

section CoordinatePlaneModels

/-- Helper constructing a nonzero point in `ℙ K (Fin 3 → K)` from a nonzero vector. -/
private def mkPt {K : Type*} [Field K] (v : Fin 3 → K) (hv : v ≠ 0) : ℙ K (Fin 3 → K) :=
  Projectivization.mk K v hv

/-- Over any field `K`, `PG₂(K)` satisfies `DesarguesForward`. -/
theorem ofField_desarguesForward (K : Type*) [Field K] :
    DesarguesForward (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)) := by
  let _ := ofField.projectivePlane K
  have _ : Nontrivial (ℙ K (Fin 3 → K)) :=
    ProjectivePlane.nontrivial_points (L := ℙ K (Fin 3 → K))
  intro A B C A' B' C' S X Y Z h hi
  have hab := h.tri₁.ne₁₂
  have hac := h.tri₁.ne₁₃
  have hbc := h.tri₁.ne₂₃
  have ha'b' := h.tri₂.ne₁₂
  have ha'c' := h.tri₂.ne₁₃
  have hb'c' := h.tri₂.ne₂₃
  exact ofField.desargues h.tri₁ h.tri₂ ⟨S, h.persp⟩
    (mem_join_left hab) (mem_join_right hab)
    (mem_join_left hac) (mem_join_right hac)
    (mem_join_left hbc) (mem_join_right hbc)
    (mem_join_left ha'b') (mem_join_right ha'b')
    (mem_join_left ha'c') (mem_join_right ha'c')
    (mem_join_left hb'c') (mem_join_right hb'c')
    (h.side_ne_side hab ha'b')
    (h.swap₂₃.side_ne_side hac ha'c')
    (h.swap₁₂.swap₂₃.side_ne_side hbc hb'c')
    ⟨(collinearTriple_iff_mem_join hab).mp hi.x_ab,
      (collinearTriple_iff_mem_join ha'b').mp hi.x_a'b'⟩
    ⟨(collinearTriple_iff_mem_join hac).mp hi.y_ac,
      (collinearTriple_iff_mem_join ha'c').mp hi.y_a'c'⟩
    ⟨(collinearTriple_iff_mem_join hbc).mp hi.z_bc,
      (collinearTriple_iff_mem_join hb'c').mp hi.z_b'c'⟩

/-- Over any field `K`, `PG₂(K)` satisfies full `Desargues` (both directions). -/
theorem ofField_desargues (K : Type*) [Field K] :
    Desargues (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)) := by
  let _ := ofField.projectivePlane K
  exact ⟨ofField_desarguesForward K,
    desarguesForward_iff_converse.mp (ofField_desarguesForward K)⟩

/-- Over any field `K`, `PG₂(K)` satisfies all Desargues specializations and perspective/little
Pappus theorems (`HD`, `LD`, `wLD`, `cwLD`, `wD`, `cD`, `sPP`, `pP`, `LP`). -/
theorem ofField_all_desargues_specializations (K : Type*) [Field K] :
    HomologueDesargues (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)) ∧
    LittleDesargues (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)) ∧
    WeakLittleDesargues (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)) ∧
    ConverseWeakLittleDesargues (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)) ∧
    WeakDesargues (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)) ∧
    CollapsingDesargues (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)) ∧
    StrongPerspectivePappus (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)) ∧
    PerspectivePappus (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)) ∧
    LittlePappus (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)) := by
  let _ := ofField.projectivePlane K
  have hDF := ofField_desarguesForward K
  have hHD := desargues_implies_hd hDF
  have hLD := desargues_implies_ld hDF
  have hwLD := ld_implies_wld hLD
  have hsPP := wld_implies_spp hwLD
  exact ⟨hHD, hLD, hwLD, wld_implies_cwld hwLD, ld_iff_wd.mp hLD, ld_iff_cd.mp hLD,
    hsPP, spp_implies_pp hsPP, wld_implies_lp hwLD⟩

/-- Helper: if `p, q, r` are collinear in `PG₂(K)` with `p ≠ q` and `r ≠ p`, then some nonzero
scalar multiple of `r.rep` equals `t • p.rep + q.rep`. -/
private lemma rep_eq_linear_comb_of_collinear {K : Type*} [Field K]
    {p q r : ℙ K (Fin 3 → K)} (hpq : p ≠ q) (hrp : r ≠ p)
    (hcol : CollinearTriple (ℙ K (Fin 3 → K)) p q r) :
    ∃ t : K, ∃ s : K, s ≠ 0 ∧ s • r.rep = t • p.rep + q.rep := by
  have hdet : Matrix.det (Matrix.of ![p.rep, q.rep, r.rep]) = 0 :=
    (ofField.collinearTriple_iff_det_rep_eq_zero p q r).mp hcol
  have hlin : ¬ LinearIndependent K ![p.rep, q.rep, r.rep] := by
    intro hli
    have hunit : IsUnit (Matrix.det (Matrix.of ![p.rep, q.rep, r.rep])) := by
      rw [← Matrix.isUnit_iff_isUnit_det]
      exact (Matrix.linearIndependent_row_iff_isUnit (A := Matrix.of ![p.rep, q.rep, r.rep])).mp
        hli
    exact hunit.ne_zero hdet
  rw [Fintype.not_linearIndependent_iff] at hlin
  obtain ⟨g, hsum, i₀, hi₀⟩ := hlin
  have hsum' : g 0 • p.rep + g 1 • q.rep + g 2 • r.rep = 0 := by
    simpa [Fin.sum_univ_three, add_assoc] using hsum
  have hg2 : g 2 ≠ 0 := by
    intro h2
    rw [h2, zero_smul, add_zero] at hsum'
    have hg1 : g 1 ≠ 0 := by
      intro h1
      rw [h1, zero_smul, add_zero] at hsum'
      have hg0 : g 0 = 0 := (smul_eq_zero.mp hsum').resolve_right p.rep_ne_zero
      fin_cases i₀ <;> contradiction
    have hq_eq : q.rep = (-(g 1)⁻¹ * g 0) • p.rep := by
      have h1 : g 1 • q.rep = (-g 0) • p.rep := by
        rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hsum'
      calc q.rep = (g 1)⁻¹ • (g 1 • q.rep) := by rw [inv_smul_smul₀ hg1]
        _ = (g 1)⁻¹ • ((-g 0) • p.rep) := by rw [h1]
        _ = (-(g 1)⁻¹ * g 0) • p.rep := by rw [smul_smul]; ring_nf
    apply hpq.symm
    rw [← Projectivization.mk_rep q, ← Projectivization.mk_rep p, Projectivization.mk_eq_mk_iff']
    exact ⟨-(g 1)⁻¹ * g 0, hq_eq.symm⟩
  have hg1 : g 1 ≠ 0 := by
    intro h1
    rw [h1, zero_smul, add_zero] at hsum'
    have hr_eq : r.rep = (-(g 2)⁻¹ * g 0) • p.rep := by
      have h2 : g 2 • r.rep = (-g 0) • p.rep := by
        rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hsum'
      calc r.rep = (g 2)⁻¹ • (g 2 • r.rep) := by rw [inv_smul_smul₀ hg2]
        _ = (g 2)⁻¹ • ((-g 0) • p.rep) := by rw [h2]
        _ = (-(g 2)⁻¹ * g 0) • p.rep := by rw [smul_smul]; ring_nf
    apply hrp
    rw [← Projectivization.mk_rep r, ← Projectivization.mk_rep p, Projectivization.mk_eq_mk_iff']
    exact ⟨-(g 2)⁻¹ * g 0, hr_eq.symm⟩
  refine ⟨(g 1)⁻¹ * g 0, -(g 1)⁻¹ * g 2, mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hg1)) hg2, ?_⟩
  ext j
  have hj := congr_fun hsum' j
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hj ⊢
  field_simp [hg1]
  linear_combination -hj

/-- Helper: collinearity of `mk u, mk v, mk w` holds if `w = x • u + y • v`. -/
private lemma collinearTriple_mk_of_linear_comb {K : Type*} [Field K]
    {u v w : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (x y : K) (h : w = x • u + y • v) :
    CollinearTriple (ℙ K (Fin 3 → K)) (mkPt u hu) (mkPt v hv) (mkPt w hw) := by
  rw [mkPt, mkPt, mkPt, ofField.collinearTriple_mk_iff_det_eq_zero]
  rw [h, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Over any field `K`, `PG₂(K)` satisfies Pappus' theorem (`thm:pp`,
`projectiveplane_DM.tex:155-157`). -/
theorem ofField_pappus (K : Type*) [Field K] :
    Pappus (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)) := by
  let _ := ofField.projectivePlane K
  intro A B C A' B' C' l₁ l₂ M A'' B'' C'' hc hx
  have hMAA' : IsTriangle (ℙ K (Fin 3 → K)) M A A' := by
    intro ⟨l, hM, hA, hA'⟩
    have hl1 : l = l₁ := line_eq_of_mem_mem hc.a_ne_m.symm hM hA hc.m_mem₁ hc.a_mem
    have hA'_l1 : A' ∈ l₁ := hl1 ▸ hA'
    exact hc.a'_ne_m (point_eq_of_mem_mem hc.lines_ne hA'_l1 hc.m_mem₁ hc.a'_mem hc.m_mem₂)
  have hdet0 : Matrix.det (Matrix.of ![M.rep, A.rep, A'.rep]) ≠ 0 :=
    (ofField.isTriangle_iff_det_rep_ne_zero M A A').mp hMAA'
  have hli : LinearIndependent K ![M.rep, A.rep, A'.rep] :=
    (Matrix.linearIndependent_row_iff_isUnit (A := Matrix.of ![M.rep, A.rep, A'.rep])).mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet0))
  have hlin_nz : ∀ c₀ c₁ c₂ : K, (c₀ ≠ 0 ∨ c₁ ≠ 0 ∨ c₂ ≠ 0) →
      c₀ • M.rep + c₁ • A.rep + c₂ • A'.rep ≠ 0 := by
    intro c₀ c₁ c₂ hne hzero
    have h0 := Fintype.linearIndependent_iff.mp hli ![c₀, c₁, c₂]
      (by simpa [Fin.sum_univ_three, add_assoc] using hzero)
    rcases hne with h | h | h
    · exact h (h0 0)
    · exact h (h0 1)
    · exact h (h0 2)
  obtain ⟨b, sb, hsb, hB_rep⟩ := rep_eq_linear_comb_of_collinear hc.a_ne_m.symm hc.b_ne_m
    ⟨l₁, hc.m_mem₁, hc.a_mem, hc.b_mem⟩
  obtain ⟨c, sc, hsc, hC_rep⟩ := rep_eq_linear_comb_of_collinear hc.a_ne_m.symm hc.c_ne_m
    ⟨l₁, hc.m_mem₁, hc.a_mem, hc.c_mem⟩
  obtain ⟨b', sb', hsb', hB'_rep⟩ := rep_eq_linear_comb_of_collinear hc.a'_ne_m.symm hc.b'_ne_m
    ⟨l₂, hc.m_mem₂, hc.a'_mem, hc.b'_mem⟩
  obtain ⟨c', sc', hsc', hC'_rep⟩ := rep_eq_linear_comb_of_collinear hc.a'_ne_m.symm hc.c'_ne_m
    ⟨l₂, hc.m_mem₂, hc.a'_mem, hc.c'_mem⟩
  have hb_ne : b ≠ 0 := by
    intro rfl
    apply hc.ab_ne.symm
    rw [← Projectivization.mk_rep B, ← Projectivization.mk_rep A, Projectivization.mk_eq_mk_iff']
    exact ⟨sb⁻¹, (inv_smul_eq_iff₀ hsb).mpr (by simpa using hB_rep.symm)⟩
  have hc_ne : c ≠ 0 := by
    intro rfl
    apply hc.ac_ne.symm
    rw [← Projectivization.mk_rep C, ← Projectivization.mk_rep A, Projectivization.mk_eq_mk_iff']
    exact ⟨sc⁻¹, (inv_smul_eq_iff₀ hsc).mpr (by simpa using hC_rep.symm)⟩
  have hb'_ne : b' ≠ 0 := by
    intro rfl
    apply hc.a'b'_ne.symm
    rw [← Projectivization.mk_rep B', ← Projectivization.mk_rep A', Projectivization.mk_eq_mk_iff']
    exact ⟨sb'⁻¹, (inv_smul_eq_iff₀ hsb').mpr (by simpa using hB'_rep.symm)⟩
  have hc'_ne : c' ≠ 0 := by
    intro rfl
    apply hc.a'c'_ne.symm
    rw [← Projectivization.mk_rep C', ← Projectivization.mk_rep A', Projectivization.mk_eq_mk_iff']
    exact ⟨sc'⁻¹, (inv_smul_eq_iff₀ hsc').mpr (by simpa using hC'_rep.symm)⟩
  have hbc_ne : b ≠ c := by
    intro rfl
    apply hc.bc_ne
    rw [← Projectivization.mk_rep B, ← Projectivization.mk_rep C, Projectivization.mk_eq_mk_iff']
    refine ⟨sb⁻¹ * sc, ?_⟩
    have h1 : sb • B.rep = sc • C.rep := hB_rep.trans hC_rep.symm
    ext j; have hj := congr_fun h1 j; simp only [Pi.smul_apply, smul_eq_mul] at hj ⊢
    field_simp [hsb]; linear_combination -hj
  have hb'c'_ne : b' ≠ c' := by
    intro rfl
    apply hc.b'c'_ne
    rw [← Projectivization.mk_rep B', ← Projectivization.mk_rep C', Projectivization.mk_eq_mk_iff']
    refine ⟨sb'⁻¹ * sc', ?_⟩
    have h1 : sb' • B'.rep = sc' • C'.rep := hB'_rep.trans hC'_rep.symm
    ext j; have hj := congr_fun h1 j; simp only [Pi.smul_apply, smul_eq_mul] at hj ⊢
    field_simp [hsb']; linear_combination -hj
  have hA_eq : A = mkPt A.rep A.rep_ne_zero := (Projectivization.mk_rep A).symm
  have hA'_eq : A' = mkPt A'.rep A'.rep_ne_zero := (Projectivization.mk_rep A').symm
  have hB_nz : b • M.rep + A.rep ≠ 0 := by
    simpa [one_smul, zero_smul, add_zero] using hlin_nz b 1 0 (Or.inl hb_ne)
  have hC_nz : c • M.rep + A.rep ≠ 0 := by
    simpa [one_smul, zero_smul, add_zero] using hlin_nz c 1 0 (Or.inl hc_ne)
  have hB'_nz : b' • M.rep + A'.rep ≠ 0 := by
    simpa [one_smul, zero_smul, add_zero] using hlin_nz b' 0 1 (Or.inl hb'_ne)
  have hC'_nz : c' • M.rep + A'.rep ≠ 0 := by
    simpa [one_smul, zero_smul, add_zero] using hlin_nz c' 0 1 (Or.inl hc'_ne)
  have hB_eq : B = mkPt (b • M.rep + A.rep) hB_nz := by
    rw [← Projectivization.mk_rep B, mkPt, Projectivization.mk_eq_mk_iff']
    exact ⟨sb⁻¹, (inv_smul_eq_iff₀ hsb).mpr hB_rep.symm⟩
  have hC_eq : C = mkPt (c • M.rep + A.rep) hC_nz := by
    rw [← Projectivization.mk_rep C, mkPt, Projectivization.mk_eq_mk_iff']
    exact ⟨sc⁻¹, (inv_smul_eq_iff₀ hsc).mpr hC_rep.symm⟩
  have hB'_eq : B' = mkPt (b' • M.rep + A'.rep) hB'_nz := by
    rw [← Projectivization.mk_rep B', mkPt, Projectivization.mk_eq_mk_iff']
    exact ⟨sb'⁻¹, (inv_smul_eq_iff₀ hsb').mpr hB'_rep.symm⟩
  have hC'_eq : C' = mkPt (c' • M.rep + A'.rep) hC'_nz := by
    rw [← Projectivization.mk_rep C', mkPt, Projectivization.mk_eq_mk_iff']
    exact ⟨sc'⁻¹, (inv_smul_eq_iff₀ hsc').mpr hC'_rep.symm⟩
  let vC'' : Fin 3 → K := (b * b') • M.rep + b' • A.rep + b • A'.rep
  let vB'' : Fin 3 → K := (c * c') • M.rep + c' • A.rep + c • A'.rep
  let vA'' : Fin 3 → K := (b * b' - c * c') • M.rep + (b' - c') • A.rep + (b - c) • A'.rep
  have hvC'' : vC'' ≠ 0 := hlin_nz _ _ _ (Or.inr (Or.inl hb'_ne))
  have hvB'' : vB'' ≠ 0 := hlin_nz _ _ _ (Or.inr (Or.inl hc'_ne))
  have hvA'' : vA'' ≠ 0 := hlin_nz _ _ _ (Or.inr (Or.inl (sub_ne_zero.mpr hb'c'_ne)))
  have hC''_eq : C'' = mkPt vC'' hvC'' := by
    have hAB' : A ≠ B' := fun h ↦ hc.a_ne_m
      (point_eq_of_mem_mem hc.lines_ne hc.a_mem hc.m_mem₁ (h ▸ hc.b'_mem) hc.m_mem₂)
    have hA'B : A' ≠ B := fun h ↦ hc.b_ne_m
      (point_eq_of_mem_mem hc.lines_ne hc.b_mem hc.m_mem₁ (h ▸ hc.a'_mem) hc.m_mem₂)
    have hnc : ¬ CollinearTriple (ℙ K (Fin 3 → K)) A B' A' := by
      intro ⟨l, hA, hB', hA'⟩
      have hl : l = l₂ := line_eq_of_mem_mem hc.a'b'_ne hA' hB' hc.a'_mem hc.b'_mem
      exact hc.a_ne_m (point_eq_of_mem_mem hc.lines_ne hc.a_mem hc.m_mem₁ (hl ▸ hA) hc.m_mem₂)
    refine eq_of_collinear_inter hAB' hA'B (Or.inl hnc) hx.c''_ab' hx.c''_a'b ?_ ?_
    · rw [hA_eq, hB'_eq]
      exact collinearTriple_mk_of_linear_comb A.rep_ne_zero hB'_nz hvC'' b' b
        (by ext j; simp [vC'']; ring)
    · rw [hA'_eq, hB_eq]
      exact collinearTriple_mk_of_linear_comb A'.rep_ne_zero hB_nz hvC'' b b'
        (by ext j; simp [vC'']; ring)
  have hB''_eq : B'' = mkPt vB'' hvB'' := by
    have hAC' : A ≠ C' := fun h ↦ hc.a_ne_m
      (point_eq_of_mem_mem hc.lines_ne hc.a_mem hc.m_mem₁ (h ▸ hc.c'_mem) hc.m_mem₂)
    have hA'C : A' ≠ C := fun h ↦ hc.c_ne_m
      (point_eq_of_mem_mem hc.lines_ne hc.c_mem hc.m_mem₁ (h ▸ hc.a'_mem) hc.m_mem₂)
    have hnc : ¬ CollinearTriple (ℙ K (Fin 3 → K)) A C' A' := by
      intro ⟨l, hA, hC', hA'⟩
      have hl : l = l₂ := line_eq_of_mem_mem hc.a'c'_ne hA' hC' hc.a'_mem hc.c'_mem
      exact hc.a_ne_m (point_eq_of_mem_mem hc.lines_ne hc.a_mem hc.m_mem₁ (hl ▸ hA) hc.m_mem₂)
    refine eq_of_collinear_inter hAC' hA'C (Or.inl hnc) hx.b''_ac' hx.b''_a'c ?_ ?_
    · rw [hA_eq, hC'_eq]
      exact collinearTriple_mk_of_linear_comb A.rep_ne_zero hC'_nz hvB'' c' c
        (by ext j; simp [vB'']; ring)
    · rw [hA'_eq, hC_eq]
      exact collinearTriple_mk_of_linear_comb A'.rep_ne_zero hC_nz hvB'' c c'
        (by ext j; simp [vB'']; ring)
  have hA''_eq : A'' = mkPt vA'' hvA'' := by
    have hBC' : B ≠ C' := fun h ↦ hc.b_ne_m
      (point_eq_of_mem_mem hc.lines_ne hc.b_mem hc.m_mem₁ (h ▸ hc.c'_mem) hc.m_mem₂)
    have hB'C : B' ≠ C := fun h ↦ hc.c_ne_m
      (point_eq_of_mem_mem hc.lines_ne hc.c_mem hc.m_mem₁ (h ▸ hc.b'_mem) hc.m_mem₂)
    have hnc : ¬ CollinearTriple (ℙ K (Fin 3 → K)) B C' B' := by
      intro ⟨l, hB, hC', hB'⟩
      have hl : l = l₂ := line_eq_of_mem_mem hc.b'c'_ne hB' hC' hc.b'_mem hc.c'_mem
      exact hc.b_ne_m (point_eq_of_mem_mem hc.lines_ne hc.b_mem hc.m_mem₁ (hl ▸ hB) hc.m_mem₂)
    refine eq_of_collinear_inter hBC' hB'C (Or.inl hnc) hx.a''_bc' hx.a''_b'c ?_ ?_
    · rw [hB_eq, hC'_eq]
      exact collinearTriple_mk_of_linear_comb hB_nz hC'_nz hvA'' (b' - c') (b - c)
        (by ext j; simp [vA'']; ring)
    · rw [hB'_eq, hC_eq]
      exact collinearTriple_mk_of_linear_comb hB'_nz hC_nz hvA'' (b - c) (b' - c')
        (by ext j; simp [vA'']; ring)
  rw [hA''_eq, hB''_eq, hC''_eq]
  exact (collinearTriple_mk_of_linear_comb hvC'' hvB'' hvA'' 1 (-1)
    (by ext j; simp [vA'', vB'', vC'']; ring)).rotateRight.swap₂₃

/-- Over any field `K`, `PG₂(K)` satisfies the Pappus–Brianchon theorem (`thm:pb`). -/
theorem ofField_pappusBrianchon (K : Type*) [Field K] :
    PappusBrianchon (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)) := by
  let _ := ofField.projectivePlane K
  exact pappus_iff_pappusBrianchon.mp (ofField_pappus K)

end CoordinatePlaneModels

section NonVacuityWitnesses

/-- Helper checking `v ≠ 0` in `Fin 3 → ℝ` when coordinate `i` is nonzero. -/
private lemma vec_ne_zero {v : Fin 3 → ℝ} (i : Fin 3) (hi : v i ≠ 0) : v ≠ 0 :=
  fun h ↦ hi (by simpa using congr_fun h i)

/-- Non-vacuity witness for `WeakLittleDesargues` in `PG₂(ℝ)`: there exists a concrete
non-degenerate perspective triangle pair `(A, B, C)` and `(A', B', C')` with center `S` on the
axis `XY` and `A' ∈ BC`. -/
theorem nonvacuous_wld_real :
    ∃ A B C A' B' C' S X Y Z : ℙ ℝ (Fin 3 → ℝ),
      IsPerspectiveTrianglePair (ℙ ℝ (Fin 3 → ℝ)) A B C A' B' C' S ∧
      IsSideIntersections (ℙ ℝ (Fin 3 → ℝ)) A B C A' B' C' X Y Z ∧
      CollinearTriple (ℙ ℝ (Fin 3 → ℝ)) S X Y ∧
      CollinearTriple (ℙ ℝ (Fin 3 → ℝ)) A' B C := by
  let _ := ofField.projectivePlane ℝ
  -- In affine coordinates (x, y, 1) with axis at infinity z = 0:
  -- Triangle A=(0,0,1), B=(1,0,1), C=(0,1,1); translate by (1/2, 1/2, 0) so A'=(1/2,1/2,1) ∈ BC!
  let A := mkPt (![0, 0, 1] : Fin 3 → ℝ) (vec_ne_zero 2 one_ne_zero)
  let B := mkPt (![1, 0, 1] : Fin 3 → ℝ) (vec_ne_zero 2 one_ne_zero)
  let C := mkPt (![0, 1, 1] : Fin 3 → ℝ) (vec_ne_zero 2 one_ne_zero)
  let A' := mkPt (![1, 1, 2] : Fin 3 → ℝ) (vec_ne_zero 2 (by norm_num))
  let B' := mkPt (![3, 1, 2] : Fin 3 → ℝ) (vec_ne_zero 2 (by norm_num))
  let C' := mkPt (![1, 3, 2] : Fin 3 → ℝ) (vec_ne_zero 2 (by norm_num))
  let S := mkPt (![1, 1, 0] : Fin 3 → ℝ) (vec_ne_zero 0 one_ne_zero)
  let X := mkPt (![1, 0, 0] : Fin 3 → ℝ) (vec_ne_zero 0 one_ne_zero)
  let Y := mkPt (![0, 1, 0] : Fin 3 → ℝ) (vec_ne_zero 1 one_ne_zero)
  let Z := mkPt (![1, -1, 0] : Fin 3 → ℝ) (vec_ne_zero 0 one_ne_zero)
  have hne : ∀ {u v : Fin 3 → ℝ} (hu : u ≠ 0) (hv : v ≠ 0),
      (u 0 * v 1 ≠ u 1 * v 0 ∨ u 0 * v 2 ≠ u 2 * v 0 ∨ u 1 * v 2 ≠ u 2 * v 1) →
      mkPt u hu ≠ mkPt v hv := by
    intro u v hu hv h hmk
    rw [mkPt, mkPt, Projectivization.mk_eq_mk_iff'] at hmk
    obtain ⟨c, hc⟩ := hmk
    have h0 := congr_fun hc 0
    have h1 := congr_fun hc 1
    have h2 := congr_fun hc 2
    simp only [Pi.smul_apply, smul_eq_mul] at h0 h1 h2
    rcases h with h | h | h <;> apply h <;> simp only [← h0, ← h1, ← h2] <;> ring
  have hcol_det : ∀ {u v w : Fin 3 → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0),
      Matrix.det (Matrix.of ![u, v, w]) = 0 →
      CollinearTriple (ℙ ℝ (Fin 3 → ℝ)) (mkPt u hu) (mkPt v hv) (mkPt w hw) := fun hu hv hw hd ↦
    (ofField.collinearTriple_mk_iff_det_eq_zero hu hv hw).mpr hd
  have htri_det : ∀ {u v w : Fin 3 → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0),
      Matrix.det (Matrix.of ![u, v, w]) ≠ 0 →
      IsTriangle (ℙ ℝ (Fin 3 → ℝ)) (mkPt u hu) (mkPt v hv) (mkPt w hw) := fun hu hv hw hd ↦
    (ofField.isTriangle_mk_iff_det_ne_zero hu hv hw).mpr hd
  refine ⟨A, B, C, A', B', C', S, X, Y, Z, ?_, ?_, ?_, ?_⟩
  · refine
      { tri₁ := htri_det _ _ _ (by rw [Matrix.det_fin_three]; norm_num)
        tri₂ := htri_det _ _ _ (by rw [Matrix.det_fin_three]; norm_num)
        persp := ⟨hcol_det _ _ _ (by rw [Matrix.det_fin_three]; norm_num),
          hcol_det _ _ _ (by rw [Matrix.det_fin_three]; norm_num),
          hcol_det _ _ _ (by rw [Matrix.det_fin_three]; norm_num)⟩
        center_ne_a := hne _ _ (by norm_num)
        center_ne_b := hne _ _ (by norm_num)
        center_ne_c := hne _ _ (by norm_num)
        center_ne_a' := hne _ _ (by norm_num)
        center_ne_b' := hne _ _ (by norm_num)
        center_ne_c' := hne _ _ (by norm_num)
        ne_a := hne _ _ (by norm_num)
        ne_b := hne _ _ (by norm_num)
        ne_c := hne _ _ (by norm_num)
        ray_ab := htri_det _ _ _ (by rw [Matrix.det_fin_three]; norm_num)
        ray_ac := htri_det _ _ _ (by rw [Matrix.det_fin_three]; norm_num)
        ray_bc := htri_det _ _ _ (by rw [Matrix.det_fin_three]; norm_num) }
  · exact
      { x_ab := hcol_det _ _ _ (by rw [Matrix.det_fin_three]; norm_num)
        x_a'b' := hcol_det _ _ _ (by rw [Matrix.det_fin_three]; norm_num)
        y_ac := hcol_det _ _ _ (by rw [Matrix.det_fin_three]; norm_num)
        y_a'c' := hcol_det _ _ _ (by rw [Matrix.det_fin_three]; norm_num)
        z_bc := hcol_det _ _ _ (by rw [Matrix.det_fin_three]; norm_num)
        z_b'c' := hcol_det _ _ _ (by rw [Matrix.det_fin_three]; norm_num) }
  · exact hcol_det _ _ _ (by rw [Matrix.det_fin_three]; norm_num)
  · exact hcol_det _ _ _ (by rw [Matrix.det_fin_three]; norm_num)

/-- Non-vacuity witness for `StrongPerspectivePappus` (and `LittlePappus`) in `PG₂(ℝ)`:
there exist two distinct lines meeting at `M` carrying perspective triples `(A, B, C)` and
`(A', B', C')` from center `S ∉ l₁, l₂`, together with their cross-points `A'', B'', C''`. -/
theorem nonvacuous_spp_real :
    ∃ (A B C A' B' C' : ℙ ℝ (Fin 3 → ℝ)) (l₁ l₂ : ℙ ℝ (Fin 3 → ℝ))
      (M S A'' B'' C'' : ℙ ℝ (Fin 3 → ℝ)),
      IsPappusConfig (ℙ ℝ (Fin 3 → ℝ)) A B C A' B' C' l₁ l₂ M ∧
      InPerspectiveFromPoint (ℙ ℝ (Fin 3 → ℝ)) A B C A' B' C' S ∧
      S ∉ l₁ ∧ S ∉ l₂ ∧
      IsPappusCrossPoints (ℙ ℝ (Fin 3 → ℝ)) A B C A' B' C' A'' B'' C'' := by
  let _ := ofField.projectivePlane ℝ
  -- Line l₁: y = 0 ([0,1,0]), Line l₂: x = 0 ([1,0,0]), M = [0,0,1].
  -- Center S = [1,1,0] (at infinity, lines x - y = const).
  -- A=[1,0,1], B=[2,0,1], C=[3,0,1]; A'=[0,-1,1], B'=[0,-2,1], C'=[0,-3,1].
  -- Check S=[1,1,0] on AA': [1,0,1] - [0,-1,1] = [1,1,0]! Same for BB', CC'!
  -- Cross-points:
  -- C'' = AB' ∩ A'B: AB' = 2x - y = 2, A'B = x - 2y = 2 => x=2/3, y=-2/3 => [2, -2, 3].
  -- B'' = AC' ∩ A'C: AC' = 3x - y = 3, A'C = x - 3y = 3 => x=3/4, y=-3/4 => [3, -3, 4].
  -- A'' = BC' ∩ B'C: BC' = 3x - 2y = 6, B'C = 2x - 3y = 6 => x=6/5, y=-6/5 => [6, -6, 5].
  let l₁ := mkPt (![0, 1, 0] : Fin 3 → ℝ) (vec_ne_zero 1 one_ne_zero)
  let l₂ := mkPt (![1, 0, 0] : Fin 3 → ℝ) (vec_ne_zero 0 one_ne_zero)
  let M := mkPt (![0, 0, 1] : Fin 3 → ℝ) (vec_ne_zero 2 one_ne_zero)
  let S := mkPt (![1, 1, 0] : Fin 3 → ℝ) (vec_ne_zero 0 one_ne_zero)
  let A := mkPt (![1, 0, 1] : Fin 3 → ℝ) (vec_ne_zero 2 one_ne_zero)
  let B := mkPt (![2, 0, 1] : Fin 3 → ℝ) (vec_ne_zero 2 one_ne_zero)
  let C := mkPt (![3, 0, 1] : Fin 3 → ℝ) (vec_ne_zero 2 one_ne_zero)
  let A' := mkPt (![0, -1, 1] : Fin 3 → ℝ) (vec_ne_zero 2 one_ne_zero)
  let B' := mkPt (![0, -2, 1] : Fin 3 → ℝ) (vec_ne_zero 2 one_ne_zero)
  let C' := mkPt (![0, -3, 1] : Fin 3 → ℝ) (vec_ne_zero 2 one_ne_zero)
  let A'' := mkPt (![6, -6, 5] : Fin 3 → ℝ) (vec_ne_zero 2 (by norm_num))
  let B'' := mkPt (![3, -3, 4] : Fin 3 → ℝ) (vec_ne_zero 2 (by norm_num))
  let C'' := mkPt (![2, -2, 3] : Fin 3 → ℝ) (vec_ne_zero 2 (by norm_num))
  have hne : ∀ {u v : Fin 3 → ℝ} (hu : u ≠ 0) (hv : v ≠ 0),
      (u 0 * v 1 ≠ u 1 * v 0 ∨ u 0 * v 2 ≠ u 2 * v 0 ∨ u 1 * v 2 ≠ u 2 * v 1) →
      mkPt u hu ≠ mkPt v hv := by
    intro u v hu hv h hmk
    rw [mkPt, mkPt, Projectivization.mk_eq_mk_iff'] at hmk
    obtain ⟨c, hc⟩ := hmk
    have h0 := congr_fun hc 0
    have h1 := congr_fun hc 1
    have h2 := congr_fun hc 2
    simp only [Pi.smul_apply, smul_eq_mul] at h0 h1 h2
    rcases h with h | h | h <;> apply h <;> simp only [← h0, ← h1, ← h2] <;> ring
  have hmem : ∀ {u w : Fin 3 → ℝ} (hu : u ≠ 0) (hw : w ≠ 0),
      u 0 * w 0 + u 1 * w 1 + u 2 * w 2 = 0 → mkPt u hu ∈ mkPt w hw := by
    intro u w hu hw h
    rw [mkPt, mkPt, ofField.mem_iff, Projectivization.orthogonal_mk]
    simpa [dotProduct, Fin.sum_univ_three, add_assoc] using h
  have hnmem : ∀ {u w : Fin 3 → ℝ} (hu : u ≠ 0) (hw : w ≠ 0),
      u 0 * w 0 + u 1 * w 1 + u 2 * w 2 ≠ 0 → mkPt u hu ∉ mkPt w hw := by
    intro u w hu hw h hmem'
    rw [mkPt, mkPt, ofField.mem_iff, Projectivization.orthogonal_mk] at hmem'
    exact h (by simpa [dotProduct, Fin.sum_univ_three, add_assoc] using hmem')
  have hcol_det : ∀ {u v w : Fin 3 → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0),
      Matrix.det (Matrix.of ![u, v, w]) = 0 →
      CollinearTriple (ℙ ℝ (Fin 3 → ℝ)) (mkPt u hu) (mkPt v hv) (mkPt w hw) := fun hu hv hw hd ↦
    (ofField.collinearTriple_mk_iff_det_eq_zero hu hv hw).mpr hd
  refine ⟨A, B, C, A', B', C', l₁, l₂, M, S, A'', B'', C'', ?_, ?_, ?_, ?_, ?_⟩
  · exact
      { lines_ne := hne _ _ (by norm_num)
        m_mem₁ := hmem _ _ (by norm_num)
        m_mem₂ := hmem _ _ (by norm_num)
        a_mem := hmem _ _ (by norm_num)
        b_mem := hmem _ _ (by norm_num)
        c_mem := hmem _ _ (by norm_num)
        a'_mem := hmem _ _ (by norm_num)
        b'_mem := hmem _ _ (by norm_num)
        c'_mem := hmem _ _ (by norm_num)
        ab_ne := hne _ _ (by norm_num)
        ac_ne := hne _ _ (by norm_num)
        bc_ne := hne _ _ (by norm_num)
        a'b'_ne := hne _ _ (by norm_num)
        a'c'_ne := hne _ _ (by norm_num)
        b'c'_ne := hne _ _ (by norm_num)
        a_ne_m := hne _ _ (by norm_num)
        b_ne_m := hne _ _ (by norm_num)
        c_ne_m := hne _ _ (by norm_num)
        a'_ne_m := hne _ _ (by norm_num)
        b'_ne_m := hne _ _ (by norm_num)
        c'_ne_m := hne _ _ (by norm_num) }
  · exact ⟨hcol_det _ _ _ (by rw [Matrix.det_fin_three]; norm_num),
      hcol_det _ _ _ (by rw [Matrix.det_fin_three]; norm_num),
      hcol_det _ _ _ (by rw [Matrix.det_fin_three]; norm_num)⟩
  · exact hnmem _ _ (by norm_num)
  · exact hnmem _ _ (by norm_num)
  · exact
      { a''_bc' := hcol_det _ _ _ (by rw [Matrix.det_fin_three]; norm_num)
        a''_b'c := hcol_det _ _ _ (by rw [Matrix.det_fin_three]; norm_num)
        b''_ac' := hcol_det _ _ _ (by rw [Matrix.det_fin_three]; norm_num)
        b''_a'c := hcol_det _ _ _ (by rw [Matrix.det_fin_three]; norm_num)
        c''_ab' := hcol_det _ _ _ (by rw [Matrix.det_fin_three]; norm_num)
        c''_a'b := hcol_det _ _ _ (by rw [Matrix.det_fin_three]; norm_num) }

end NonVacuityWitnesses

end Papers.arxiv_2305_08859
