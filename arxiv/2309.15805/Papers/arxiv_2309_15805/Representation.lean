module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anar Assanova, Elmira Bakirova, Roza
   Uteshova, "Novel approach for solving multipoint boundary value problem for
   integro-differential equation", arXiv:2309.15805, https://arxiv.org/abs/2309.15805. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_15805.RightEndpoint

import TauCeti.Analysis.Matrix.Normed

/-!
# Piecewise Gluing and Equivalence of Lemma 2.1

Proof of Lemma 2.1(a)–(b) (`main.tex`, lines 265–281): for a regular partition
`Δ_m ∈ σ(k, [0, T])`, classical solutions `x*(t)` of the degenerate-kernel multipoint boundary
value problem (2.1)–(2.2) correspond bijectively via piecewise gluing `x*(t) = λ_r + u_r(t)` on
`[t_{r-1}, t_r)`, `x*(T) = λ_m + u_m(T)` to pairs `(λ*, u*[·])` solving the algebraic system
`Q_*(Δ_m) λ* = -F_*(Δ_m)` (Equation (2.22)) and the special Cauchy problem (2.3)–(2.4).

## Main declarations

* `Papers.arxiv_2309_15805.gluePiecewise`,
  `Papers.arxiv_2309_15805.glueContinuousMap`:
  piecewise gluing `x*(t) = λ_r + u_r(t)` across `[t_{r-1}, t_r]` and continuity on `[0, T]`.
* `Papers.arxiv_2309_15805.lemma_2_1_a`,
  `Papers.arxiv_2309_15805.lemma_2_1_b`:
  necessity and sufficiency parts of Lemma 2.1.

## Source correspondence

- Section 2, Equations (2.20)–(2.22), Lemma 2.1 (`main.tex`, lines 265–281):
  `Papers.arxiv_2309_15805.gluePiecewise`,
  `Papers.arxiv_2309_15805.glueContinuousMap`,
  `Papers.arxiv_2309_15805.lemma_2_1_a`,
  `Papers.arxiv_2309_15805.lemma_2_1_b`.

## Formalization Notes

None.
-/

public section

open scoped Matrix Matrix.Norms.Operator Topology

namespace Papers.arxiv_2309_15805

/-! ### Auxiliary Continuous-Map and Interval-Integral Helpers -/

section GluingHelpers

private theorem continuous_finset_sum_g {ι X E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_linftyOp_g {n : ℕ} {M : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hM : Continuous M) :
    @Continuous ℝ (Matrix (Fin n) (Fin n) ℝ) _
      (Matrix.linftyOpTopologicalSpace (Fin n) (Fin n) ℝ) M := by
  rwa [Matrix.linftyOpTopologicalSpace_eq]

private noncomputable def mulVecCLM_g {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  M.mulVecLin.toContinuousLinearMap

private noncomputable def mulVecOpCLM_g (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :=
  LinearMap.mkContinuous
    { toFun := mulVecCLM_g
      map_add' := fun M N ↦ by ext x i; simp [mulVecCLM_g]
      map_smul' := fun c M ↦ by ext x i; simp [mulVecCLM_g] }
    1
    (fun M ↦ by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun x ↦
        Matrix.linfty_opNorm_mulVec M x)

private theorem continuous_mulVec_g {n : ℕ}
    {M : ℝ → Matrix (Fin n) (Fin n) ℝ} (hM : Continuous M)
    {v : ℝ → (Fin n → ℝ)} (hv : Continuous v) :
    Continuous fun t ↦ M t *ᵥ v t :=
  ((mulVecOpCLM_g n).continuous.comp (continuous_linftyOp_g hM)).clm_apply hv

private theorem continuous_linearPropagator_left_g {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A) (t : ℝ) :
    Continuous fun τ : ℝ ↦ TauCeti.linearPropagator A t τ :=
  (TauCeti.continuous_linearPropagator (continuous_linftyOp_g hA)).comp
    (continuous_const.prodMk continuous_id)

private theorem cauchyOp_mulVec_const_g {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    {P : ℝ → Matrix (Fin n) (Fin n) ℝ} (hP : Continuous P)
    (v : Fin n → ℝ) (a t : ℝ) :
    cauchyOp hT A P a t *ᵥ v = cauchyVecOp hT A (fun τ ↦ P τ *ᵥ v) a t := by
  rw [cauchyOp_def, cauchyVecOp_def]
  have hcont : Continuous fun τ : ℝ ↦ TauCeti.linearPropagator (extendMatrix hT A) t τ * P τ :=
    (continuous_linearPropagator_left_g (continuous_extendMatrix hT A) t).mul hP
  let rightMulV : Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Fin n → ℝ) :=
    LinearMap.mkContinuous
      { toFun := fun M ↦ M *ᵥ v
        map_add' := fun M N ↦ Matrix.add_mulVec M N v
        map_smul' := fun c M ↦ Matrix.smul_mulVec c M v }
      ‖v‖
      (fun M ↦ mul_comm ‖M‖ ‖v‖ ▸ Matrix.linfty_opNorm_mulVec M v)
  simpa [rightMulV, Matrix.mulVec_mulVec] using
    (rightMulV.intervalIntegral_comp_comm
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) a t)).symm

private theorem intervalIntegral_finset_sum_g {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → ℝ → E} (hf : ∀ i ∈ s, Continuous (f i)) (a b : ℝ) :
    (∫ τ in a..b, ∑ i ∈ s, f i τ) = ∑ i ∈ s, ∫ τ in a..b, f i τ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s' hx ih =>
    simp_rw [Finset.sum_insert hx]
    have hsi : IntervalIntegrable (fun τ ↦ ∑ i ∈ s', f i τ) MeasureTheory.volume a b := by
      have heq : (fun τ ↦ ∑ i ∈ s', f i τ) = ∑ i ∈ s', f i := by ext τ; simp
      rw [heq]
      exact IntervalIntegrable.sum s' fun i hi ↦
        (hf i (Finset.mem_insert_of_mem hi)).intervalIntegrable a b
    rw [intervalIntegral.integral_add (μ := MeasureTheory.volume)
      ((hf x (Finset.mem_insert_self x s')).intervalIntegrable a b) hsi,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem integral_Icc_eq_sum_subintervals {n : ℕ} {T : ℝ} (Δ : Partition T)
    {g : ℝ → (Fin n → ℝ)} (hg : Continuous g) :
    (∫ τ in (0 : ℝ)..T, g τ) = ∑ r : Fin Δ.m, ∫ τ in Δ.left r..Δ.right r, g τ := by
  have hind (k : ℕ) (hk : k ≤ Δ.m) :
      (∫ τ in (0 : ℝ)..Δ.nodes ⟨k, Nat.lt_succ_of_le hk⟩, g τ) =
        ∑ r : Fin k,
          ∫ τ in Δ.nodes (Fin.castLE (Nat.lt_succ_of_le hk) r.castSucc)..
            Δ.nodes (Fin.castLE (Nat.lt_succ_of_le hk) r.succ), g τ := by
    induction k with
    | zero => simp [Δ.left_eq]
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      have hprev :
          (∑ i : Fin k,
            ∫ τ in Δ.nodes (Fin.castLE (Nat.lt_succ_of_le hk) i.castSucc.castSucc)..
              Δ.nodes (Fin.castLE (Nat.lt_succ_of_le hk) i.castSucc.succ), g τ) =
          ∫ τ in (0 : ℝ)..Δ.nodes ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩, g τ := by
        rw [ih (Nat.le_of_succ_le hk)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 2
      have hlast1 : Fin.castLE (Nat.lt_succ_of_le hk) (Fin.last k).castSucc =
          ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ := Fin.ext rfl
      have hlast2 : Fin.castLE (Nat.lt_succ_of_le hk) (Fin.last k).succ =
          ⟨k + 1, Nat.lt_succ_of_le hk⟩ := Fin.ext rfl
      rw [hprev, hlast1, hlast2]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)).symm
  have hm := hind Δ.m le_rfl
  rw [Δ.right_eq] at hm
  rw [hm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Partition.left_def, Partition.right_def]
  congr 2

end GluingHelpers

/-! ### Piecewise Gluing and Lemma 2.1 -/

section Lemma21

/-- Piecewise gluing `x*(t) = λ_r + u_r(t)` on `[t_{r-1}, t_r)` (`r = 1,…,m`) and
`x*(T) = λ_m + u_m(T)` (Lemma 2.1, lines 275–279). -/
noncomputable def gluePiecewise {n : ℕ} {T : ℝ} {Δ : Partition T}
    (lam : Fin Δ.m → Fin n → ℝ) (u : PiecewiseCont n Δ) (t : ℝ) : Fin n → ℝ :=
  if ht : 0 ≤ t ∧ t < T then
    let r : Fin Δ.m := Classical.choose (Δ.existsUnique_mem_Ico ht).exists
    lam r + extendSubinterval r (u r) t
  else
    let m' : Fin Δ.m := ⟨Δ.m - 1, Nat.sub_lt Δ.hm zero_lt_one⟩
    lam m' + u m' ⟨Δ.right m', Set.right_mem_Icc.mpr (Δ.left_le_right m')⟩

/-- Definitional unfolding of `Papers.arxiv_2309_15805.gluePiecewise`. -/
theorem gluePiecewise_def {n : ℕ} {T : ℝ} {Δ : Partition T}
    (lam : Fin Δ.m → Fin n → ℝ) (u : PiecewiseCont n Δ) (t : ℝ) :
    gluePiecewise lam u t =
      if ht : 0 ≤ t ∧ t < T then
        let r : Fin Δ.m := Classical.choose (Δ.existsUnique_mem_Ico ht).exists
        lam r + extendSubinterval r (u r) t
      else
        let m' : Fin Δ.m := ⟨Δ.m - 1, Nat.sub_lt Δ.hm zero_lt_one⟩
        lam m' + u m' ⟨Δ.right m', Set.right_mem_Icc.mpr (Δ.left_le_right m')⟩ := by
  rw [gluePiecewise]

private theorem gluePiecewise_eq_on_Ico {n : ℕ} {T : ℝ} {Δ : Partition T}
    (lam : Fin Δ.m → Fin n → ℝ) (u : PiecewiseCont n Δ)
    (r : Fin Δ.m) {t : ℝ} (ht : t ∈ Set.Ico (Δ.left r) (Δ.right r)) :
    gluePiecewise lam u t = lam r + extendSubinterval r (u r) t := by
  have htIco : 0 ≤ t ∧ t < T :=
    ⟨(Δ.zero_le_left r).trans ht.1, ht.2.trans_le (Δ.right_le_T r)⟩
  rw [gluePiecewise]
  split_ifs
  set hex := (Δ.existsUnique_mem_Ico htIco).exists
  have hr_spec : t ∈ Set.Ico (Δ.left (Classical.choose hex)) (Δ.right (Classical.choose hex)) :=
    Classical.choose_spec hex
  have hr_eq : Classical.choose hex = r :=
    (Δ.existsUnique_mem_Ico htIco).unique hr_spec ht
  dsimp only
  rw [hr_eq]

private theorem gluePiecewise_eq_on_Icc {n : ℕ} {T : ℝ} {Δ : Partition T}
    (lam : Fin Δ.m → Fin n → ℝ) (u : PiecewiseCont n Δ)
    (hmatch : ∀ (p : Fin Δ.m) (hp : p.val + 1 < Δ.m),
      lam p + u p ⟨Δ.right p, Set.right_mem_Icc.mpr (Δ.left_le_right p)⟩ =
        lam ⟨p.val + 1, hp⟩)
    (hu0 : ∀ r : Fin Δ.m, u r ⟨Δ.left r, Set.left_mem_Icc.mpr (Δ.left_le_right r)⟩ = 0)
    (r : Fin Δ.m) {t : ℝ} (ht : t ∈ Set.Icc (Δ.left r) (Δ.right r)) :
    gluePiecewise lam u t = lam r + u r ⟨t, ht⟩ := by
  rcases ht.2.eq_or_lt with rfl | hlt
  · by_cases hr_last : r.val + 1 < Δ.m
    · let r' : Fin Δ.m := ⟨r.val + 1, hr_last⟩
      have hleft_r' : Δ.left r' = Δ.right r := by
        rw [Partition.left_def, Partition.right_def]
        rfl
      have hmem : Δ.right r ∈ Set.Ico (Δ.left r') (Δ.right r') :=
        ⟨hleft_r'.le, hleft_r' ▸ Δ.left_lt_right r'⟩
      rw [gluePiecewise_eq_on_Ico lam u r' hmem,
        extendSubinterval_apply_mem r' (u r') ⟨hmem.1, hmem.2.le⟩]
      have hu_zero : u r' ⟨Δ.right r, ⟨hmem.1, hmem.2.le⟩⟩ = 0 := by
        have hsub : (⟨Δ.right r, ⟨hmem.1, hmem.2.le⟩⟩ : Set.Icc (Δ.left r') (Δ.right r')) =
            ⟨Δ.left r', Set.left_mem_Icc.mpr (Δ.left_le_right r')⟩ :=
          Subtype.ext hleft_r'.symm
        rw [hsub, hu0 r']
      rw [hu_zero, add_zero, ← hmatch r hr_last]
    · have hm := Δ.hm
      have hr_isLt := r.isLt
      have hr_eq : r = ⟨Δ.m - 1, Nat.sub_lt hm zero_lt_one⟩ := by
        ext; dsimp only; omega
      have hright_T : Δ.right r = T := by
        rw [Partition.right_def]
        have hsucc : r.succ = ⟨Δ.m, Nat.lt_succ_self Δ.m⟩ := by
          ext; simp only [Fin.val_succ, hr_eq]; omega
        rw [hsucc, Δ.right_eq]
      have hnot : ¬(0 ≤ Δ.right r ∧ Δ.right r < T) := fun h ↦ by linarith [h.2]
      rw [gluePiecewise]
      split_ifs
      subst hr_eq
      rfl
  · rw [gluePiecewise_eq_on_Ico lam u r ⟨ht.1, hlt⟩, extendSubinterval_apply_mem r (u r) ht]

/-- Continuous global trajectory `x* ∈ C([0, T], ℝ^n)` obtained by gluing `λ_r + u_r(t)` across
subintervals when the interior continuity conditions `λ_p + u_p(t_p) = λ_{p+1}` hold. -/
noncomputable def glueContinuousMap {n : ℕ} {T : ℝ} {Δ : Partition T}
    (lam : Fin Δ.m → Fin n → ℝ) (u : PiecewiseCont n Δ)
    (hmatch : ∀ (p : Fin Δ.m) (hp : p.val + 1 < Δ.m),
      lam p + u p ⟨Δ.right p, Set.right_mem_Icc.mpr (Δ.left_le_right p)⟩ =
        lam ⟨p.val + 1, hp⟩)
    (hu0 : ∀ r : Fin Δ.m, u r ⟨Δ.left r, Set.left_mem_Icc.mpr (Δ.left_le_right r)⟩ = 0) :
    C(Set.Icc 0 T, Fin n → ℝ) where
  toFun t := gluePiecewise lam u t.1
  continuous_toFun := by
    have hcontOn : ContinuousOn (gluePiecewise lam u) (Set.Icc 0 T) := by
      intro t ht
      have hsub_cont (r : Fin Δ.m) :
          ContinuousOn (gluePiecewise lam u) (Set.Icc (Δ.left r) (Δ.right r)) := by
        have heq : Set.EqOn (gluePiecewise lam u)
            (fun s ↦ lam r + u r (Set.projIcc (Δ.left r) (Δ.right r) (Δ.left_le_right r) s))
            (Set.Icc (Δ.left r) (Δ.right r)) := by
          intro s hs
          dsimp only
          rw [gluePiecewise_eq_on_Icc lam u hmatch hu0 r hs,
            Set.projIcc_of_mem (Δ.left_le_right r) hs]
        exact (continuous_const.add
          ((u r).continuous.comp continuous_projIcc)).continuousOn.congr heq
      obtain ⟨r, hr⟩ := Δ.exists_mem_Icc ht
      rcases hr.2.eq_or_lt with rfl | hlt
      · by_cases hr_succ : r.val + 1 < Δ.m
        · let r' : Fin Δ.m := ⟨r.val + 1, hr_succ⟩
          have hleft_r' : Δ.left r' = Δ.right r := by
            rw [Partition.left_def, Partition.right_def]; rfl
          have hnhds_r' :
              Set.Icc (Δ.left r') (Δ.right r') ∈
                nhdsWithin (Δ.right r) (Set.Ici (Δ.right r)) := by
            rw [← hleft_r']
            exact Icc_mem_nhdsGE (Δ.left_lt_right r')
          have hleft_c : ContinuousWithinAt (gluePiecewise lam u) (Set.Iic (Δ.right r))
              (Δ.right r) :=
            ((hsub_cont r) _ hr).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE (Δ.left_lt_right r))
          have hright_c : ContinuousWithinAt (gluePiecewise lam u) (Set.Ici (Δ.right r))
              (Δ.right r) := by
            have hr'_mem : Δ.right r ∈ Set.Icc (Δ.left r') (Δ.right r') :=
              ⟨hleft_r'.le, hleft_r' ▸ Δ.left_le_right r'⟩
            exact ((hsub_cont r') _ hr'_mem).mono_of_mem_nhdsWithin hnhds_r'
          have hunion := hleft_c.union hright_c
          rw [Set.Iic_union_Ici] at hunion
          exact (hunion.continuousAt Filter.univ_mem).continuousWithinAt
        · have hr_last : r.succ = ⟨Δ.m, Nat.lt_succ_self Δ.m⟩ := by
            ext; simp only [Fin.val_succ]; omega
          have hright_T : Δ.right r = T := by
            rw [Partition.right_def, hr_last, Δ.right_eq]
          have hlt_T : Δ.left r < T := by
            have := Δ.left_lt_right r
            linarith
          have hnhds : Set.Icc (Δ.left r) (Δ.right r) ∈ nhdsWithin (Δ.right r) (Set.Icc 0 T) := by
            rw [hright_T]
            exact nhdsWithin_mono T Set.Icc_subset_Iic_self (Icc_mem_nhdsLE hlt_T)
          exact ((hsub_cont r) _ hr).mono_of_mem_nhdsWithin hnhds
      · rcases hr.1.eq_or_lt with rfl | hgt
        · by_cases hr0 : r.val = 0
          · have hr_zero : r.castSucc = 0 := by ext; simp [hr0]
            have hleft_0 : Δ.left r = 0 := by
              rw [Partition.left_def, hr_zero, Δ.left_eq]
            have hgt_0 : (0 : ℝ) < Δ.right r := by
              rw [← hleft_0]
              exact Δ.left_lt_right r
            have hnhds : Set.Icc (Δ.left r) (Δ.right r) ∈ nhdsWithin (Δ.left r) (Set.Icc 0 T) := by
              rw [hleft_0]
              exact nhdsWithin_mono 0 Set.Icc_subset_Ici_self (Icc_mem_nhdsGE hgt_0)
            exact ((hsub_cont r) _ hr).mono_of_mem_nhdsWithin hnhds
          · let r_prev : Fin Δ.m :=
              ⟨r.val - 1, (Nat.sub_lt (Nat.pos_of_ne_zero hr0) zero_lt_one).trans r.isLt⟩
            have hright_prev : Δ.right r_prev = Δ.left r := by
              rw [Partition.right_def, Partition.left_def]; congr 1; ext; dsimp [r_prev]; omega
            have hnhds_prev :
                Set.Icc (Δ.left r_prev) (Δ.right r_prev) ∈
                  nhdsWithin (Δ.left r) (Set.Iic (Δ.left r)) := by
              rw [← hright_prev]
              exact Icc_mem_nhdsLE (Δ.left_lt_right r_prev)
            have hleft_c : ContinuousWithinAt (gluePiecewise lam u) (Set.Iic (Δ.left r))
                (Δ.left r) := by
              have hp_mem : Δ.left r ∈ Set.Icc (Δ.left r_prev) (Δ.right r_prev) :=
                ⟨hright_prev ▸ Δ.left_le_right r_prev, hright_prev.ge⟩
              exact ((hsub_cont r_prev) _ hp_mem).mono_of_mem_nhdsWithin hnhds_prev
            have hright_c : ContinuousWithinAt (gluePiecewise lam u) (Set.Ici (Δ.left r))
                (Δ.left r) :=
              ((hsub_cont r) _ hr).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE (Δ.left_lt_right r))
            have hunion := hleft_c.union hright_c
            rw [Set.Iic_union_Ici] at hunion
            exact (hunion.continuousAt Filter.univ_mem).continuousWithinAt
        · exact (((hsub_cont r) _ hr).continuousAt
            (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨hgt, hlt⟩)
              Set.Ioo_subset_Icc_self)).continuousWithinAt
    exact hcontOn.comp_continuous continuous_subtype_val (fun t ↦ t.2)

@[simp]
theorem glueContinuousMap_apply {n : ℕ} {T : ℝ} {Δ : Partition T}
    (lam : Fin Δ.m → Fin n → ℝ) (u : PiecewiseCont n Δ)
    (hmatch : ∀ (p : Fin Δ.m) (hp : p.val + 1 < Δ.m),
      lam p + u p ⟨Δ.right p, Set.right_mem_Icc.mpr (Δ.left_le_right p)⟩ =
        lam ⟨p.val + 1, hp⟩)
    (hu0 : ∀ r : Fin Δ.m, u r ⟨Δ.left r, Set.left_mem_Icc.mpr (Δ.left_le_right r)⟩ = 0)
    (t : Set.Icc 0 T) :
    glueContinuousMap lam u hmatch hu0 t = gluePiecewise lam u t.1 := by
  rw [glueContinuousMap, ContinuousMap.coe_mk]

private theorem matrixQStar_mulVec_add_vecFStar_eq_zero_iff {n k : ℕ} {T : ℝ}
    {A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)}
    {φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)}
    {Δ : Partition T} (hreg : IsRegularPartition A φ ψ Δ)
    {B : Fin (Δ.m + 1) → Matrix (Fin n) (Fin n) ℝ}
    {f : C(Set.Icc 0 T, Fin n → ℝ)} {d : Fin n → ℝ}
    {lam : Fin Δ.m → Fin n → ℝ} {u : PiecewiseCont n Δ}
    (hu : IsSpecialCauchySolution A φ ψ Δ f lam u) :
    matrixQStar A φ ψ Δ B *ᵥ (fun r : Fin Δ.m × Fin n ↦ lam r.1 r.2) =
        -vecFStar A φ ψ Δ B f d ↔
      ((∑ i : Fin Δ.m, B i.castSucc *ᵥ lam i) +
        B (⟨Δ.m - 1, Nat.sub_lt Δ.hm zero_lt_one⟩ : Fin Δ.m).succ *ᵥ
          (lam ⟨Δ.m - 1, Nat.sub_lt Δ.hm zero_lt_one⟩ +
            u ⟨Δ.m - 1, Nat.sub_lt Δ.hm zero_lt_one⟩
              ⟨Δ.right _, Set.right_mem_Icc.mpr (Δ.left_le_right _)⟩) = d) ∧
      (∀ (p : Fin Δ.m) (hp : p.val + 1 < Δ.m),
        lam p + u p ⟨Δ.right p, Set.right_mem_Icc.mpr (Δ.left_le_right p)⟩ =
          lam ⟨p.val + 1, hp⟩) := by
  have hrow (q : Fin Δ.m) :
      (fun l : Fin n ↦ (matrixQStar A φ ψ Δ B *ᵥ fun r : Fin Δ.m × Fin n ↦ lam r.1 r.2) (q, l)) =
        ∑ i : Fin Δ.m, blockQStar A φ ψ Δ B q i *ᵥ lam i := by
    rw [matrixQStar_def]
    exact ofBlocks_mulVec_apply (blockQStar A φ ψ Δ B) lam q
  have hiteM (P : Prop) [Decidable P] (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (i : Fin n) :
      ((if P then M else 0) *ᵥ v) i = if P then (M *ᵥ v) i else 0 := by
    split_ifs <;> simp
  constructor
  · intro hsys
    constructor
    · ext l
      let q0 : Fin Δ.m := ⟨0, Δ.hm⟩
      let m' : Fin Δ.m := ⟨Δ.m - 1, Nat.sub_lt Δ.hm zero_lt_one⟩
      have hq0 := congr_fun hsys (q0, l)
      have hr0 := congr_fun (hrow q0) l
      rw [hr0] at hq0
      simp only [blockQStar_def, q0, ↓reduceDIte, vecFStar_def, blockFStar_def,
        Pi.neg_apply, Matrix.add_mulVec, Finset.sum_add_distrib, Finset.sum_apply,
        Pi.add_apply] at hq0
      simp_rw [hiteM _ _ _ l] at hq0
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hq0
      have hright := congr_arg (fun v ↦ (B m'.succ *ᵥ v) l)
        (specialCauchySolution_right_eq hreg hu m')
      simp only [Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_mulVec,
        Pi.add_apply, Finset.sum_apply] at hright ⊢
      dsimp only [m'] at hright ⊢
      linarith
    · intro p hp
      ext l
      let q : Fin Δ.m := ⟨p.val + 1, hp⟩
      have hq_ne : q.val ≠ 0 := by simp [q]
      have hp_eq : (⟨q.val - 1, (Nat.sub_lt (Nat.pos_of_ne_zero hq_ne) zero_lt_one).trans q.isLt⟩ :
          Fin Δ.m) = p := by ext; simp [q]
      have hq := congr_fun hsys (q, l)
      have hr := congr_fun (hrow q) l
      rw [hr] at hq
      simp only [blockQStar_def, hq_ne, ↓reduceDIte, hp_eq, vecFStar_def, blockFStar_def,
        Pi.neg_apply, Matrix.sub_mulVec, Matrix.add_mulVec,
        Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_apply,
        Pi.add_apply, Pi.sub_apply] at hq
      simp_rw [hiteM _ _ _ l] at hq
      simp only [Matrix.one_mulVec, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hq
      have hq_ite : (∑ i : Fin Δ.m, if i.val = q.val then lam i l else 0) = lam q l := by
        have hiff : ∀ i : Fin Δ.m, (i.val = q.val) ↔ (i = q) := fun i ↦ Fin.ext_iff.symm
        simp_rw [hiff]
        simp
      rw [hq_ite] at hq
      have hright := congr_fun (specialCauchySolution_right_eq hreg hu p) l
      simp only [Pi.add_apply, Finset.sum_apply] at hright ⊢
      dsimp only [q] at hq
      linarith
  · rintro ⟨hbc, hmatch⟩
    ext ⟨q, l⟩
    rw [congr_fun (hrow q) l]
    by_cases hq0 : q.val = 0
    · let m' : Fin Δ.m := ⟨Δ.m - 1, Nat.sub_lt Δ.hm zero_lt_one⟩
      simp only [blockQStar_def, hq0, ↓reduceDIte, vecFStar_def, blockFStar_def,
        Pi.neg_apply, Matrix.add_mulVec, Finset.sum_add_distrib, Finset.sum_apply, Pi.add_apply]
      simp_rw [hiteM _ _ _ l]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hbc_l :
          ∑ i : Fin Δ.m, (B i.castSucc *ᵥ lam i) l +
            ((B m'.succ *ᵥ lam m') l +
              (B m'.succ *ᵥ u m' ⟨Δ.right m', Set.right_mem_Icc.mpr (Δ.left_le_right m')⟩) l) =
          d l := by
        simpa only [Pi.add_apply, Finset.sum_apply, Matrix.mulVec_add] using congr_fun hbc l
      have hright := congr_arg (fun v ↦ (B m'.succ *ᵥ v) l)
        (specialCauchySolution_right_eq hreg hu m')
      simp only [Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_mulVec,
        Pi.add_apply, Finset.sum_apply] at hright ⊢
      dsimp only [m'] at hbc_l hright ⊢
      linarith
    · let p : Fin Δ.m := ⟨q.val - 1, (Nat.sub_lt (Nat.pos_of_ne_zero hq0) zero_lt_one).trans q.isLt⟩
      have hp_succ : p.val + 1 < Δ.m := by
        have := q.isLt
        dsimp [p]
        omega
      have hq_eq : (⟨p.val + 1, hp_succ⟩ : Fin Δ.m) = q := by
        ext; dsimp [p]; omega
      simp only [blockQStar_def, hq0, ↓reduceDIte, vecFStar_def, blockFStar_def,
        Pi.neg_apply, Matrix.sub_mulVec, Matrix.add_mulVec,
        Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_apply,
        Pi.add_apply, Pi.sub_apply]
      simp_rw [hiteM _ _ _ l]
      simp only [Matrix.one_mulVec, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hq_ite : (∑ i : Fin Δ.m, if i.val = q.val then lam i l else 0) = lam q l := by
        have hiff : ∀ i : Fin Δ.m, (i.val = q.val) ↔ (i = q) := fun i ↦ Fin.ext_iff.symm
        simp_rw [hiff]
        simp
      rw [hq_ite]
      have hm_l := congr_fun (hmatch p hp_succ) l
      rw [hq_eq] at hm_l
      have hright := congr_fun (specialCauchySolution_right_eq hreg hu p) l
      simp only [Pi.add_apply, Finset.sum_apply] at hm_l hright ⊢
      dsimp only [p] at hright ⊢
      linarith

/-- **Lemma 2.1(a) (`main.tex`, lines 268–270).** For a regular partition `Δ_m ∈ σ(k, [0, T])`,
if `x*` is a solution to the degenerate-kernel multipoint problem (2.1)–(2.2), then the vector
`λ* = (x*(t_0), …, x*(t_{m-1})) ∈ ℝ^{nm}` satisfies the algebraic system
`Q_*(Δ_m) λ* = -F_*(Δ_m)` (Equation (2.22)). -/
theorem lemma_2_1_a {n k : ℕ} {T : ℝ}
    {A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)}
    {φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)}
    {Δ : Partition T} (hreg : IsRegularPartition A φ ψ Δ)
    {B : Fin (Δ.m + 1) → Matrix (Fin n) (Fin n) ℝ}
    {f : C(Set.Icc 0 T, Fin n → ℝ)} {d : Fin n → ℝ}
    {x : C(Set.Icc 0 T, Fin n → ℝ)} (hx : IsDegenerateSolution A φ ψ Δ B f d x) :
    matrixQStar A φ ψ Δ B *ᵥ
        (fun r : Fin Δ.m × Fin n ↦ x ⟨Δ.left r.1, Δ.left_mem_Icc r.1⟩ r.2) =
      -vecFStar A φ ψ Δ B f d := by
  let lamStar : Fin Δ.m → Fin n → ℝ := fun r ↦ x ⟨Δ.left r, Δ.left_mem_Icc r⟩
  let uStar : PiecewiseCont n Δ := fun r ↦
    ⟨fun t ↦ x ⟨t.1, Δ.Icc_subset r t.2⟩ - lamStar r,
      (x.continuous.comp (continuous_inclusion (Δ.Icc_subset r))).sub continuous_const⟩
  have huStar : IsSpecialCauchySolution A φ ψ Δ f lamStar uStar := by
    rw [isSpecialCauchySolution_def, isDegenerateSolution_def, isSolution_def] at *
    refine ⟨fun r ↦ ?_, fun r t ht ↦ ?_⟩
    · simp [uStar, lamStar]
    · have hfn : Set.EqOn (extendSubinterval r (uStar r))
          (fun τ ↦ extendVec Δ.zero_le_T x τ - lamStar r)
          (Set.Ioo (Δ.left r) (Δ.right r)) := by
        intro τ hτ
        have hτ_sub : τ ∈ Set.Icc (Δ.left r) (Δ.right r) := ⟨hτ.1.le, hτ.2.le⟩
        dsimp only
        rw [extendSubinterval_apply_mem r (uStar r) hτ_sub,
          extendVec_apply_mem Δ.zero_le_T x (Δ.Icc_subset r hτ_sub)]
        rfl
      have hxt : t ∈ Set.Ioo 0 T :=
        ⟨(Δ.zero_le_left r).trans_lt ht.1, ht.2.trans_le (Δ.right_le_T r)⟩
      have ht0T : t ∈ Set.Icc 0 T := ⟨hxt.1.le, hxt.2.le⟩
      have hd := ((hx.1 t hxt).sub (hasDerivAt_const t (lamStar r))).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) hfn)
      refine hd.congr_deriv ?_
      rw [sub_zero, fredholmRhs_def]
      dsimp only
      rw [Set.projIcc_of_mem Δ.zero_le_T ht0T,
        extendMatrix_apply_mem Δ.zero_le_T A ht0T,
        extendVec_apply_mem Δ.zero_le_T f ht0T]
      have hplus : extendSubinterval r (uStar r) t + lamStar r = x ⟨t, ht0T⟩ := by
        rw [extendSubinterval_apply_mem r (uStar r) ⟨ht.1.le, ht.2.le⟩]
        simp [uStar]
      rw [hplus]
      have hint_eq :
          (∫ τ in (0 : ℝ)..T, degenerateKernel φ ψ
            (⟨t, ht0T⟩, Set.projIcc 0 T Δ.zero_le_T τ) *ᵥ
            extendVec Δ.zero_le_T x τ) =
          ∑ s : Fin Δ.m, ∑ j : Fin k,
            ∫ τ in Δ.left s..Δ.right s,
              (extendMatrix Δ.zero_le_T (φ j) t * extendMatrix Δ.zero_le_T (ψ j) τ) *ᵥ
                (extendSubinterval s (uStar s) τ + lamStar s) := by
        have hcont_g : Continuous fun τ : ℝ ↦ degenerateKernel φ ψ
            (⟨t, ht0T⟩, Set.projIcc 0 T Δ.zero_le_T τ) *ᵥ
            extendVec Δ.zero_le_T x τ :=
          continuous_mulVec_g
            ((degenerateKernel φ ψ).continuous.comp (continuous_const.prodMk continuous_projIcc))
            (continuous_extendVec Δ.zero_le_T x)
        rw [integral_Icc_eq_sum_subintervals Δ hcont_g]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hcongr2 :
            (∫ τ in Δ.left s..Δ.right s, degenerateKernel φ ψ
              (⟨t, ht0T⟩, Set.projIcc 0 T Δ.zero_le_T τ) *ᵥ
              extendVec Δ.zero_le_T x τ) =
            ∫ τ in Δ.left s..Δ.right s,
              ∑ j : Fin k,
                (extendMatrix Δ.zero_le_T (φ j) t * extendMatrix Δ.zero_le_T (ψ j) τ) *ᵥ
                  (extendSubinterval s (uStar s) τ + lamStar s) := by
          refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
          rw [Set.uIcc_of_le (Δ.left_le_right s)] at hτ
          have hτ_Icc := Δ.Icc_subset s hτ
          rw [Set.projIcc_of_mem Δ.zero_le_T hτ_Icc,
            extendVec_apply_mem Δ.zero_le_T x hτ_Icc,
            extendSubinterval_apply_mem s (uStar s) hτ]
          simp only [degenerateKernel_apply, Matrix.sum_mulVec, uStar, ContinuousMap.coe_mk,
            sub_add_cancel]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [extendMatrix_apply_mem Δ.zero_le_T (φ j) ht0T,
            extendMatrix_apply_mem Δ.zero_le_T (ψ j) hτ_Icc]
        rw [hcongr2]
        have hcont_u : Continuous fun τ : ℝ ↦ extendSubinterval s (uStar s) τ := by
          rw [funext (extendSubinterval_def s (uStar s))]
          exact (uStar s).continuous.comp continuous_projIcc
        refine intervalIntegral_finset_sum_g Finset.univ (fun j _ ↦ ?_) _ _
        exact continuous_mulVec_g
          (continuous_const.mul (continuous_extendMatrix Δ.zero_le_T (ψ j)))
          (hcont_u.add continuous_const)
      rw [hint_eq]
  rw [matrixQStar_mulVec_add_vecFStar_eq_zero_iff hreg huStar]
  rw [isDegenerateSolution_def, isSolution_def] at hx
  refine ⟨?_, fun p hp ↦ ?_⟩
  · have hbc := hx.2
    rw [Fin.sum_univ_castSucc] at hbc
    have hm := Δ.hm
    let m' : Fin Δ.m := ⟨Δ.m - 1, Nat.sub_lt hm zero_lt_one⟩
    have hlast : (Fin.last Δ.m : Fin (Δ.m + 1)) = m'.succ := by
      ext; simp [m']; omega
    have hval_last :
        lamStar m' + uStar m' ⟨Δ.right m', Set.right_mem_Icc.mpr (Δ.left_le_right m')⟩ =
          x ⟨Δ.nodes (Fin.last Δ.m), Δ.node_mem_Icc (Fin.last Δ.m)⟩ := by
      simp only [uStar, ContinuousMap.coe_mk]
      rw [add_sub_cancel]
      congr 1
      apply Subtype.ext
      dsimp only
      rw [Partition.right_def, ← hlast]
    rw [hval_last, ← hlast]
    simpa [lamStar, Partition.left_def] using hbc
  · have hsub : (⟨Δ.right p, Δ.right_mem_Icc p⟩ : Set.Icc 0 T) =
        ⟨Δ.left ⟨p.val + 1, hp⟩, Δ.left_mem_Icc ⟨p.val + 1, hp⟩⟩ := by
      apply Subtype.ext
      dsimp only
      rw [Partition.right_def, Partition.left_def]
      rfl
    simp [uStar, lamStar, hsub]

/-- **Lemma 2.1(b) (`main.tex`, lines 271–280).** For a regular partition `Δ_m ∈ σ(k, [0, T])`,
if `λ̃ ∈ ℝ^{nm}` solves `Q_*(Δ_m) λ̃ = -F_*(Δ_m)` and `ũ[·]` solves the special Cauchy problem
(2.3)–(2.4) with `λ = λ̃`, then the glued function `x̃(t) = λ̃_r + ũ_r(t)` on `[t_{r-1}, t_r)`,
`x̃(T) = λ̃_m + ũ_m(T)` is a classical solution to the degenerate-kernel problem (2.1)–(2.2). -/
theorem lemma_2_1_b {n k : ℕ} {T : ℝ}
    {A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)}
    {φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)}
    {Δ : Partition T} (hreg : IsRegularPartition A φ ψ Δ)
    {B : Fin (Δ.m + 1) → Matrix (Fin n) (Fin n) ℝ}
    {f : C(Set.Icc 0 T, Fin n → ℝ)} {d : Fin n → ℝ}
    {lam : Fin Δ.m → Fin n → ℝ}
    (hlam : matrixQStar A φ ψ Δ B *ᵥ (fun r : Fin Δ.m × Fin n ↦ lam r.1 r.2) =
      -vecFStar A φ ψ Δ B f d)
    {u : PiecewiseCont n Δ} (hu : IsSpecialCauchySolution A φ ψ Δ f lam u) :
    ∃ (hmatch : ∀ (p : Fin Δ.m) (hp : p.val + 1 < Δ.m),
      lam p + u p ⟨Δ.right p, Set.right_mem_Icc.mpr (Δ.left_le_right p)⟩ =
        lam ⟨p.val + 1, hp⟩)
      (hu0 : ∀ r : Fin Δ.m, u r ⟨Δ.left r, Set.left_mem_Icc.mpr (Δ.left_le_right r)⟩ = 0),
      IsDegenerateSolution A φ ψ Δ B f d (glueContinuousMap lam u hmatch hu0) := by
  have ⟨hbc, hmatch⟩ := (matrixQStar_mulVec_add_vecFStar_eq_zero_iff hreg hu).mp hlam
  have hu0 : ∀ r : Fin Δ.m, u r ⟨Δ.left r, Set.left_mem_Icc.mpr (Δ.left_le_right r)⟩ = 0 := by
    have hu' := hu
    rw [isSpecialCauchySolution_def] at hu'
    exact hu'.1
  refine ⟨hmatch, hu0, ?_⟩
  let x := glueContinuousMap lam u hmatch hu0
  rw [isDegenerateSolution_def, isSolution_def]
  have hx_sub (r : Fin Δ.m) {t : ℝ} (ht : t ∈ Set.Icc (Δ.left r) (Δ.right r)) :
      extendVec Δ.zero_le_T x t = lam r + extendSubinterval r (u r) t := by
    have ht0T := Δ.Icc_subset r ht
    rw [extendVec_apply_mem Δ.zero_le_T x ht0T,
      extendSubinterval_apply_mem r (u r) ht]
    exact gluePiecewise_eq_on_Icc lam u hmatch hu0 r ht
  have hint_eq (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      (∫ τ in (0 : ℝ)..T, degenerateKernel φ ψ
        (⟨t, ht⟩, Set.projIcc 0 T Δ.zero_le_T τ) *ᵥ extendVec Δ.zero_le_T x τ) =
      ∑ s : Fin Δ.m, ∑ j : Fin k,
        ∫ τ in Δ.left s..Δ.right s,
          (extendMatrix Δ.zero_le_T (φ j) t * extendMatrix Δ.zero_le_T (ψ j) τ) *ᵥ
            (extendSubinterval s (u s) τ + lam s) := by
    have hcont_g : Continuous fun τ : ℝ ↦ degenerateKernel φ ψ
        (⟨t, ht⟩, Set.projIcc 0 T Δ.zero_le_T τ) *ᵥ extendVec Δ.zero_le_T x τ :=
      continuous_mulVec_g
        ((degenerateKernel φ ψ).continuous.comp (continuous_const.prodMk continuous_projIcc))
        (continuous_extendVec Δ.zero_le_T x)
    rw [integral_Icc_eq_sum_subintervals Δ hcont_g]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hcongr2 :
        (∫ τ in Δ.left s..Δ.right s, degenerateKernel φ ψ
          (⟨t, ht⟩, Set.projIcc 0 T Δ.zero_le_T τ) *ᵥ extendVec Δ.zero_le_T x τ) =
        ∫ τ in Δ.left s..Δ.right s,
          ∑ j : Fin k,
            (extendMatrix Δ.zero_le_T (φ j) t * extendMatrix Δ.zero_le_T (ψ j) τ) *ᵥ
              (extendSubinterval s (u s) τ + lam s) := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [Set.uIcc_of_le (Δ.left_le_right s)] at hτ
      have hτ_Icc := Δ.Icc_subset s hτ
      rw [Set.projIcc_of_mem Δ.zero_le_T hτ_Icc, hx_sub s hτ]
      simp only [degenerateKernel_apply, Matrix.sum_mulVec]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [extendMatrix_apply_mem Δ.zero_le_T (φ j) ht,
        extendMatrix_apply_mem Δ.zero_le_T (ψ j) hτ_Icc, add_comm (lam s)]
    rw [hcongr2]
    have hcont_u : Continuous fun τ : ℝ ↦ extendSubinterval s (u s) τ := by
      rw [funext (extendSubinterval_def s (u s))]
      exact (u s).continuous.comp continuous_projIcc
    refine intervalIntegral_finset_sum_g Finset.univ (fun j _ ↦ ?_) _ _
    exact continuous_mulVec_g
      (continuous_const.mul (continuous_extendMatrix Δ.zero_le_T (ψ j)))
      (hcont_u.add continuous_const)
  have hderiv_sub (r : Fin Δ.m) {t : ℝ} (ht : t ∈ Set.Icc (Δ.left r) (Δ.right r)) :
      HasDerivWithinAt (fun τ ↦ lam r + extendSubinterval r (u r) τ)
        (fredholmRhs Δ.zero_le_T A (degenerateKernel φ ψ) f x t)
        (Set.Icc (Δ.left r) (Δ.right r)) t := by
    let μ := muOf Δ ψ u lam
    let g_rhs : ℝ → (Fin n → ℝ) := fun τ ↦
      extendMatrix Δ.zero_le_T A τ *ᵥ lam r +
        (∑ j : Fin k, extendMatrix Δ.zero_le_T (φ j) τ *ᵥ μ j) +
        extendVec Δ.zero_le_T f τ
    have hg_cont : Continuous g_rhs := by
      refine ((continuous_mulVec_g (continuous_extendMatrix Δ.zero_le_T A)
        continuous_const).add ?_).add (continuous_extendVec Δ.zero_le_T f)
      refine continuous_pi fun i : Fin n ↦ ?_
      simp only [Finset.sum_apply]
      exact continuous_finset_sum_g Finset.univ fun j _ ↦
        (continuous_apply i).comp (continuous_mulVec_g
          (continuous_extendMatrix Δ.zero_le_T (φ j)) continuous_const)
    have hint_rep := (isSpecialCauchySolution_iff_integral A φ ψ Δ f lam u).mp hu
    have hfun_eq {τ : ℝ} (hτ : τ ∈ Set.Icc (Δ.left r) (Δ.right r)) :
        lam r + extendSubinterval r (u r) τ =
          lam r + (TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) τ (Δ.left r) *ᵥ 0 +
            ∫ s in Δ.left r..τ,
              TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) τ s *ᵥ g_rhs s) := by
      rw [extendSubinterval_apply_mem r (u r) hτ, hint_rep r τ hτ]
      congr 1
      rw [Matrix.mulVec_zero, zero_add]
      have hcontA : Continuous fun s ↦
          TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) τ s *ᵥ
            (extendMatrix Δ.zero_le_T A s *ᵥ lam r) :=
        continuous_mulVec_g
          (continuous_linearPropagator_left_g (continuous_extendMatrix Δ.zero_le_T A) τ)
          (continuous_mulVec_g (continuous_extendMatrix Δ.zero_le_T A) continuous_const)
      have hcontΦ (j : Fin k) : Continuous fun s ↦
          TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) τ s *ᵥ
            (extendMatrix Δ.zero_le_T (φ j) s *ᵥ μ j) :=
        continuous_mulVec_g
          (continuous_linearPropagator_left_g (continuous_extendMatrix Δ.zero_le_T A) τ)
          (continuous_mulVec_g (continuous_extendMatrix Δ.zero_le_T (φ j)) continuous_const)
      have hcontSum : Continuous fun s ↦ ∑ j : Fin k,
          TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) τ s *ᵥ
            (extendMatrix Δ.zero_le_T (φ j) s *ᵥ μ j) :=
        continuous_pi fun i : Fin n ↦ by
          simp only [Finset.sum_apply]
          exact continuous_finset_sum_g Finset.univ fun j _ ↦ (continuous_apply i).comp (hcontΦ j)
      have hcontf : Continuous fun s ↦
          TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) τ s *ᵥ
            extendVec Δ.zero_le_T f s :=
        continuous_mulVec_g
          (continuous_linearPropagator_left_g (continuous_extendMatrix Δ.zero_le_T A) τ)
          (continuous_extendVec Δ.zero_le_T f)
      have h1 (s : ℝ) :
          TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) τ s *ᵥ g_rhs s =
            (TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) τ s *ᵥ
              (extendMatrix Δ.zero_le_T A s *ᵥ lam r) +
            ∑ j : Fin k, TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) τ s *ᵥ
              (extendMatrix Δ.zero_le_T (φ j) s *ᵥ μ j)) +
            TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) τ s *ᵥ
              extendVec Δ.zero_le_T f s := by
        simp only [g_rhs, Matrix.mulVec_add, Matrix.mulVec_sum]
      calc (∑ j : Fin k, cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T (φ j)) (Δ.left r) τ *ᵥ
            muOf Δ ψ u lam j) +
          cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T A) (Δ.left r) τ *ᵥ lam r +
          cauchyVecOp Δ.zero_le_T A (extendVec Δ.zero_le_T f) (Δ.left r) τ
        _ = (∫ s in Δ.left r..τ,
              TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) τ s *ᵥ
                (extendMatrix Δ.zero_le_T A s *ᵥ lam r) +
              ∑ j : Fin k, TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) τ s *ᵥ
                (extendMatrix Δ.zero_le_T (φ j) s *ᵥ μ j)) +
            ∫ s in Δ.left r..τ,
              TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) τ s *ᵥ
                extendVec Δ.zero_le_T f s := by
            rw [intervalIntegral.integral_add (μ := MeasureTheory.volume)
                (hcontA.intervalIntegrable _ _) (hcontSum.intervalIntegrable _ _),
              intervalIntegral_finset_sum_g Finset.univ (fun j _ ↦ hcontΦ j) _ _,
              cauchyOp_mulVec_const_g Δ.zero_le_T A (continuous_extendMatrix Δ.zero_le_T A) (lam r)]
            simp_rw [cauchyOp_mulVec_const_g Δ.zero_le_T A
                (continuous_extendMatrix Δ.zero_le_T (φ _)),
              cauchyVecOp_def]
            dsimp only [μ]
            abel
        _ = ∫ s in Δ.left r..τ,
              (TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) τ s *ᵥ
                (extendMatrix Δ.zero_le_T A s *ᵥ lam r) +
              ∑ j : Fin k, TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) τ s *ᵥ
                (extendMatrix Δ.zero_le_T (φ j) s *ᵥ μ j)) +
              TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) τ s *ᵥ
                extendVec Δ.zero_le_T f s :=
            (intervalIntegral.integral_add (μ := MeasureTheory.volume)
              ((hcontA.add hcontSum).intervalIntegrable _ _) (hcontf.intervalIntegrable _ _)).symm
        _ = ∫ s in Δ.left r..τ,
              TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) τ s *ᵥ g_rhs s :=
            intervalIntegral.integral_congr fun s _ ↦ (h1 s).symm
    have hd_all :
        HasDerivAt
          (fun τ ↦ lam r +
            (TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) τ (Δ.left r) *ᵥ 0 +
              ∫ s in Δ.left r..τ,
                TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) τ s *ᵥ g_rhs s))
          (0 +
            (extendMatrix Δ.zero_le_T A t *ᵥ
                (TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) t (Δ.left r) *ᵥ 0 +
                  ∫ s in Δ.left r..t,
                    TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) t s *ᵥ g_rhs s) +
              g_rhs t)) t :=
      (hasDerivAt_const t (lam r)).add
        (hasDerivAt_linearPropagator_mulVec_add_integral
          (continuous_extendMatrix Δ.zero_le_T A) hg_cont (Δ.left r) 0 t)
    have hd :
        HasDerivWithinAt (fun τ ↦ lam r + extendSubinterval r (u r) τ)
          (0 +
            (extendMatrix Δ.zero_le_T A t *ᵥ
                (TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) t (Δ.left r) *ᵥ 0 +
                  ∫ s in Δ.left r..t,
                    TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) t s *ᵥ g_rhs s) +
              g_rhs t))
          (Set.Icc (Δ.left r) (Δ.right r)) t :=
      hd_all.hasDerivWithinAt.congr (fun _ hτ ↦ hfun_eq hτ) (hfun_eq ht)
    have hval_t :
        TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) t (Δ.left r) *ᵥ 0 +
          ∫ s in Δ.left r..t,
            TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) t s *ᵥ g_rhs s =
        extendSubinterval r (u r) t :=
      add_left_cancel (hfun_eq ht).symm
    refine hd.congr_deriv ?_
    rw [zero_add, hval_t, fredholmRhs_def]
    dsimp only [g_rhs]
    have ht0T := Δ.Icc_subset r ht
    have hxt_val : x ⟨t, ht0T⟩ = lam r + extendSubinterval r (u r) t := by
      rw [← extendVec_apply_mem Δ.zero_le_T x ht0T]
      exact hx_sub r ht
    rw [Set.projIcc_of_mem Δ.zero_le_T ht0T,
      extendMatrix_apply_mem Δ.zero_le_T A ht0T,
      extendVec_apply_mem Δ.zero_le_T f ht0T,
      hxt_val, hint_eq t ht0T]
    have hsum_comm :
        (∑ s : Fin Δ.m, ∑ j : Fin k,
          ∫ τ in Δ.left s..Δ.right s,
            (extendMatrix Δ.zero_le_T (φ j) t * extendMatrix Δ.zero_le_T (ψ j) τ) *ᵥ
              (extendSubinterval s (u s) τ + lam s)) =
        ∑ j : Fin k, extendMatrix Δ.zero_le_T (φ j) t *ᵥ μ j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [μ]
      rw [muOf_def]
      simp only [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hint_cont : Continuous fun τ : ℝ ↦
          extendMatrix Δ.zero_le_T (ψ j) τ *ᵥ (extendSubinterval s (u s) τ + lam s) := by
        have hcont_u : Continuous fun τ : ℝ ↦ extendSubinterval s (u s) τ := by
          rw [funext (extendSubinterval_def s (u s))]
          exact (u s).continuous.comp continuous_projIcc
        exact continuous_mulVec_g (continuous_extendMatrix Δ.zero_le_T (ψ j))
          (hcont_u.add continuous_const)
      have hcomm := ((mulVecCLM_g (extendMatrix Δ.zero_le_T (φ j) t)).intervalIntegral_comp_comm
        (hint_cont.intervalIntegrable (μ := MeasureTheory.volume) (Δ.left s) (Δ.right s))).symm
      simpa [mulVecCLM_g, Matrix.mulVec_mulVec] using hcomm.symm
    rw [hsum_comm, Matrix.mulVec_add]
    abel
  constructor
  · intro t ht
    obtain ⟨r, hr⟩ := Δ.exists_mem_Icc ⟨ht.1.le, ht.2.le⟩
    rcases hr.2.eq_or_lt with rfl | hlt
    · have hr_succ : r.val + 1 < Δ.m := by
        by_contra hge
        have hr_last : r.succ = ⟨Δ.m, Nat.lt_succ_self Δ.m⟩ := by
          ext; simp only [Fin.val_succ]; omega
        have hright_T : Δ.right r = T := by rw [Partition.right_def, hr_last, Δ.right_eq]
        linarith [ht.2]
      let r' : Fin Δ.m := ⟨r.val + 1, hr_succ⟩
      have hleft_r' : Δ.left r' = Δ.right r := by
        rw [Partition.left_def, Partition.right_def]; rfl
      have hlt_r' : Δ.left r' < Δ.right r' := Δ.left_lt_right r'
      have hnhds_r' :
          Set.Icc (Δ.left r') (Δ.right r') ∈ nhdsWithin (Δ.right r) (Set.Ici (Δ.right r)) := by
        rw [← hleft_r']
        exact Icc_mem_nhdsGE hlt_r'
      have hleft_hd :
          HasDerivWithinAt (extendVec Δ.zero_le_T x)
            (fredholmRhs Δ.zero_le_T A (degenerateKernel φ ψ) f x (Δ.right r))
            (Set.Iic (Δ.right r)) (Δ.right r) :=
        ((hderiv_sub r hr).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun τ hτ ↦ hx_sub r hτ)
          (hx_sub r hr)).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE (Δ.left_lt_right r))
      have hright_hd :
          HasDerivWithinAt (extendVec Δ.zero_le_T x)
            (fredholmRhs Δ.zero_le_T A (degenerateKernel φ ψ) f x (Δ.right r))
            (Set.Ici (Δ.right r)) (Δ.right r) :=
        ((hderiv_sub r' ⟨hleft_r'.le, hleft_r' ▸ Δ.left_le_right r'⟩).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun τ hτ ↦ hx_sub r' hτ)
          (hx_sub r' ⟨hleft_r'.le, hleft_r' ▸ Δ.left_le_right r'⟩)).mono_of_mem_nhdsWithin
          hnhds_r'
      have hunion := hleft_hd.union hright_hd
      rw [Set.Iic_union_Ici] at hunion
      exact hunion.hasDerivAt Filter.univ_mem
    · rcases hr.1.eq_or_lt with rfl | hgt
      · have hr0 : r.val ≠ 0 := by
          intro hz
          have hr_zero : r.castSucc = 0 := by ext; simp [hz]
          have : Δ.left r = 0 := by rw [Partition.left_def, hr_zero, Δ.left_eq]
          linarith [ht.1]
        let r_prev : Fin Δ.m :=
          ⟨r.val - 1, (Nat.sub_lt (Nat.pos_of_ne_zero hr0) zero_lt_one).trans r.isLt⟩
        have hright_prev : Δ.right r_prev = Δ.left r := by
          rw [Partition.right_def, Partition.left_def]; congr 1; ext; dsimp [r_prev]; omega
        have hnhds_prev :
            Set.Icc (Δ.left r_prev) (Δ.right r_prev) ∈
              nhdsWithin (Δ.left r) (Set.Iic (Δ.left r)) := by
          rw [← hright_prev]
          exact Icc_mem_nhdsLE (Δ.left_lt_right r_prev)
        have hleft_hd :
            HasDerivWithinAt (extendVec Δ.zero_le_T x)
              (fredholmRhs Δ.zero_le_T A (degenerateKernel φ ψ) f x (Δ.left r))
              (Set.Iic (Δ.left r)) (Δ.left r) :=
          ((hderiv_sub r_prev ⟨hright_prev ▸ Δ.left_le_right r_prev, hright_prev.ge⟩)
            |>.congr_of_eventuallyEq
              (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun τ hτ ↦ hx_sub r_prev hτ)
              (hx_sub r_prev ⟨hright_prev ▸ Δ.left_le_right r_prev, hright_prev.ge⟩))
            |>.mono_of_mem_nhdsWithin hnhds_prev
        have hright_hd :
            HasDerivWithinAt (extendVec Δ.zero_le_T x)
              (fredholmRhs Δ.zero_le_T A (degenerateKernel φ ψ) f x (Δ.left r))
              (Set.Ici (Δ.left r)) (Δ.left r) :=
          ((hderiv_sub r hr).congr_of_eventuallyEq
            (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun τ hτ ↦ hx_sub r hτ)
            (hx_sub r hr)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE (Δ.left_lt_right r))
        have hunion := hleft_hd.union hright_hd
        rw [Set.Iic_union_Ici] at hunion
        exact hunion.hasDerivAt Filter.univ_mem
      · exact ((hderiv_sub r hr).hasDerivAt (Icc_mem_nhds hgt hlt)).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ⟨hgt, hlt⟩)
            fun τ hτ ↦ hx_sub r ⟨hτ.1.le, hτ.2.le⟩)
  · rw [Fin.sum_univ_castSucc]
    have hm := Δ.hm
    let m' : Fin Δ.m := ⟨Δ.m - 1, Nat.sub_lt hm zero_lt_one⟩
    have hlast : (Fin.last Δ.m : Fin (Δ.m + 1)) = m'.succ := by
      ext; simp [m']; omega
    have hcast (i : Fin Δ.m) : x ⟨Δ.nodes i.castSucc, Δ.node_mem_Icc i.castSucc⟩ = lam i := by
      have hmem : Δ.nodes i.castSucc ∈ Set.Icc (Δ.left i) (Δ.right i) :=
        ⟨(Partition.left_def Δ i).le, (Partition.left_def Δ i) ▸ Δ.left_le_right i⟩
      change gluePiecewise lam u (Δ.nodes i.castSucc) = lam i
      rw [gluePiecewise_eq_on_Icc lam u hmatch hu0 i hmem]
      have hsub : (⟨Δ.nodes i.castSucc, hmem⟩ : Set.Icc (Δ.left i) (Δ.right i)) =
          ⟨Δ.left i, Set.left_mem_Icc.mpr (Δ.left_le_right i)⟩ :=
        Subtype.ext (Partition.left_def Δ i).symm
      rw [hsub, hu0 i, add_zero]
    have hlast_val :
        x ⟨Δ.nodes (Fin.last Δ.m), Δ.node_mem_Icc (Fin.last Δ.m)⟩ =
          lam m' + u m' ⟨Δ.right m', Set.right_mem_Icc.mpr (Δ.left_le_right m')⟩ := by
      have hright_last : Δ.right m' = Δ.nodes (Fin.last Δ.m) := by
        rw [Partition.right_def, ← hlast]
      have hmem : Δ.nodes (Fin.last Δ.m) ∈ Set.Icc (Δ.left m') (Δ.right m') :=
        ⟨hright_last ▸ Δ.left_le_right m', hright_last.ge⟩
      change gluePiecewise lam u (Δ.nodes (Fin.last Δ.m)) = _
      rw [gluePiecewise_eq_on_Icc lam u hmatch hu0 m' hmem]
      congr 2
      apply Subtype.ext
      dsimp only
      exact hright_last.symm
    have hB_last : B (Fin.last Δ.m) = B m'.succ := congr_arg B hlast
    have hsum_eq :
        (∑ i : Fin Δ.m, B i.castSucc *ᵥ x ⟨Δ.nodes i.castSucc, Δ.node_mem_Icc i.castSucc⟩) =
          ∑ i : Fin Δ.m, B i.castSucc *ᵥ lam i :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hcast i]
    rw [hsum_eq, hlast_val, hB_last]
    exact hbc

end Lemma21

end Papers.arxiv_2309_15805
