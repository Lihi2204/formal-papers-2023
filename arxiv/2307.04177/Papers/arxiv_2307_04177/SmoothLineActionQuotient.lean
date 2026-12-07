module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Bravetti, S. Grillo, J. C. Marrero, E.
   Padron, "Kirillov structures and reduction of Hamiltonian systems by scaling and standard
   symmetries", arXiv:2307.04177 (v3), https://arxiv.org/abs/2307.04177. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.Kirillov.QuotientLine

/-!
# Transparent `EquivariantLineBundleQuotient` Helper for `SmoothLineBundleAction`

Local helper constructing the quotient smooth real line bundle `LocalQuotientLine act` and the
`Kirillov.EquivariantLineBundleQuotient q_K V (LocalQuotientLine act)` equivalence with explicit
`sectionAction` accessor theorems for `PaperLib.Kirillov.SmoothLineBundleAction`.
-/

public section

noncomputable section

open Bundle Filter Kirillov Manifold PaperLib.Kirillov Set
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2307_04177

namespace SmoothActionQuotient

section Helpers

variable {K : Type*} {V : K → Type*}

private theorem mk_cast_snd {z : TotalSpace ℝ V} {y : K} (h : z.proj = y) :
    (⟨y, h ▸ z.2⟩ : TotalSpace ℝ V) = z := by
  cases z with
  | mk x v =>
    dsimp only at h
    subst h
    rfl

private theorem mk_zero_eq_of_eq [∀ x, Zero (V x)] {x y : K} (h : x = y) :
    (⟨x, (0 : V x)⟩ : TotalSpace ℝ V) = ⟨y, (0 : V y)⟩ := by
  cases h
  rfl

private theorem cast_add [∀ x, Add (V x)] {x y : K} (h : x = y) (v₁ v₂ : V x) :
    (h ▸ (v₁ + v₂) : V y) = (h ▸ v₁) + (h ▸ v₂) := by
  cases h
  rfl

private theorem cast_smul [∀ x, SMul ℝ (V x)] {x y : K} (h : x = y) (c : ℝ) (v : V x) :
    (h ▸ (c • v) : V y) = c • (h ▸ v) := by
  cases h
  rfl

private theorem triv_snd_symmₗ [TopologicalSpace K] [TopologicalSpace (TotalSpace ℝ V)]
    [∀ k, AddCommGroup (V k)] [∀ k, Module ℝ (V k)]
    (e : Trivialization ℝ (π ℝ V)) [e.IsLinear ℝ]
    {k : K} (hk : k ∈ e.baseSet) (a : ℝ) : (e ⟨k, e.symmₗ ℝ k a⟩).2 = a := by
  have h := congrFun (Trivialization.coe_linearMapAt_of_mem (R := ℝ) e hk) (e.symmₗ ℝ k a)
  exact h.symm.trans (e.linearMapAt_symmₗ (R := ℝ) hk a)

private theorem triv_symmₗ_snd [TopologicalSpace K] [TopologicalSpace (TotalSpace ℝ V)]
    [∀ k, AddCommGroup (V k)] [∀ k, Module ℝ (V k)]
    (e : Trivialization ℝ (π ℝ V)) [e.IsLinear ℝ]
    {k : K} (hk : k ∈ e.baseSet) (v : V k) : e.symmₗ ℝ k (e ⟨k, v⟩).2 = v := by
  have h := congrFun (Trivialization.coe_linearMapAt_of_mem (R := ℝ) e hk) v
  exact (congrArg (e.symmₗ ℝ k) h.symm).trans (e.symmₗ_linearMapAt (R := ℝ) hk v)

private theorem triv_eq_of_snd_eq [TopologicalSpace K] [TopologicalSpace (TotalSpace ℝ V)]
    [∀ k, AddCommGroup (V k)] [∀ k, Module ℝ (V k)]
    (e : Trivialization ℝ (π ℝ V)) [e.IsLinear ℝ]
    {k : K} (hk : k ∈ e.baseSet) {v₁ v₂ : V k} (h : (e ⟨k, v₁⟩).2 = (e ⟨k, v₂⟩).2) :
    v₁ = v₂ := by
  rw [← triv_symmₗ_snd e hk v₁, ← triv_symmₗ_snd e hk v₂, h]

private theorem triv_snd_smul_symmₗ_one [TopologicalSpace K] [TopologicalSpace (TotalSpace ℝ V)]
    [∀ k, AddCommGroup (V k)] [∀ k, Module ℝ (V k)]
    (e : Trivialization ℝ (π ℝ V)) [e.IsLinear ℝ]
    {k : K} (hk : k ∈ e.baseSet) (a : ℝ) :
    (e ⟨k, a • e.symmₗ ℝ k 1⟩).2 = a := by
  rw [(e.linear ℝ hk).map_smul, triv_snd_symmₗ e hk 1, smul_eq_mul, mul_one]

private theorem triv_snd_smul_symmₗ_one_eq [TopologicalSpace K] [TopologicalSpace (TotalSpace ℝ V)]
    [∀ k, AddCommGroup (V k)] [∀ k, Module ℝ (V k)]
    (e : Trivialization ℝ (π ℝ V)) [e.IsLinear ℝ]
    {k : K} (hk : k ∈ e.baseSet) (v : V k) :
    (e ⟨k, v⟩).2 • e.symmₗ ℝ k 1 = v :=
  triv_eq_of_snd_eq e hk (triv_snd_smul_symmₗ_one e hk (e ⟨k, v⟩).2)

private theorem triv_snd_zero [TopologicalSpace K] [TopologicalSpace (TotalSpace ℝ V)]
    [∀ k, AddCommGroup (V k)] [∀ k, Module ℝ (V k)]
    (e : Trivialization ℝ (π ℝ V)) [e.IsLinear ℝ]
    {k : K} (hk : k ∈ e.baseSet) : (e ⟨k, 0⟩).2 = 0 := by
  have h := congrFun (Trivialization.coe_linearMapAt_of_mem (R := ℝ) e hk) (0 : V k)
  exact h.symm.trans (map_zero _)

end Helpers

section SmoothTrivHelpers

variable {EK HK K : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
  [TopologicalSpace K] [ChartedSpace HK K]
  {V : K → Type*} [TopologicalSpace (TotalSpace ℝ V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [FiberBundle ℝ V] [VectorBundle ℝ ℝ V] [ContMDiffVectorBundle ∞ ℝ V IK]

private theorem contMDiffOn_mk_symmₗ_one
    (e : Trivialization ℝ (π ℝ V)) [MemTrivializationAtlas e] :
    ContMDiffOn IK (IK.prod 𝓘(ℝ, ℝ)) ∞
      (fun x ↦ (⟨x, e.symmₗ ℝ x 1⟩ : TotalSpace ℝ V)) e.baseSet := by
  intro x₁ hx₁
  apply ContMDiffAt.contMDiffWithinAt
  rw [Bundle.contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_id, ?_⟩
  let e₁ := trivializationAt ℝ V x₁
  have hx₁_e₁ : x₁ ∈ e₁.baseSet := mem_baseSet_trivializationAt ℝ V x₁
  have hnbhd : e.baseSet ∩ e₁.baseSet ∈ 𝓝 x₁ :=
    (e.open_baseSet.inter e₁.open_baseSet).mem_nhds ⟨hx₁, hx₁_e₁⟩
  have hcc : ContMDiffAt IK 𝓘(ℝ, ℝ →L[ℝ] ℝ) ∞
      (fun x ↦ (e.coordChangeL ℝ e₁ x : ℝ →L[ℝ] ℝ)) x₁ :=
    (contMDiffOn_coordChangeL (IB := IK) e e₁).contMDiffAt hnbhd
  have heval : ContMDiffAt IK 𝓘(ℝ, ℝ) ∞ (fun x ↦ (e.coordChangeL ℝ e₁ x : ℝ →L[ℝ] ℝ) 1) x₁ :=
    hcc.clm_apply (contMDiffAt_const (c := (1 : ℝ)))
  refine heval.congr_of_eventuallyEq ?_
  filter_upwards [hnbhd] with x hx
  have h1 := e.coordChangeL_apply (R := ℝ) e₁ hx (1 : ℝ)
  rw [Trivialization.symmₗ_apply e hx.1]
  exact h1.symm

private theorem contMDiffOn_trivialization_snd
    (e : Trivialization ℝ (π ℝ V)) [MemTrivializationAtlas e] :
    ContMDiffOn (IK.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun z : TotalSpace ℝ V ↦ (e z).2) (π ℝ V ⁻¹' e.baseSet) := by
  intro z₀ hz₀
  apply ContMDiffAt.contMDiffWithinAt
  let e₀ := trivializationAt ℝ V z₀.proj
  have hz₀_e₀ : z₀.proj ∈ e₀.baseSet := mem_baseSet_trivializationAt ℝ V z₀.proj
  have hnbhd : π ℝ V ⁻¹' (e₀.baseSet ∩ e.baseSet) ∈ 𝓝 z₀ :=
    ((e₀.open_baseSet.inter e.open_baseSet).preimage
      (FiberBundle.continuous_proj ℝ V)).mem_nhds ⟨hz₀_e₀, hz₀⟩
  have hcc : ContMDiffAt (IK.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ →L[ℝ] ℝ) ∞
      (fun z : TotalSpace ℝ V ↦ (e₀.coordChangeL ℝ e z.proj : ℝ →L[ℝ] ℝ)) z₀ :=
    ((contMDiffOn_coordChangeL (IB := IK) e₀ e).contMDiffAt
      ((e₀.open_baseSet.inter e.open_baseSet).mem_nhds ⟨hz₀_e₀, hz₀⟩)).comp z₀
      (Bundle.contMDiffAt_proj V)
  have hfst : ContMDiffAt (IK.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun z : TotalSpace ℝ V ↦ (e₀ z).2) z₀ := by
    have hid : ContMDiffAt (IK.prod 𝓘(ℝ, ℝ)) (IK.prod 𝓘(ℝ, ℝ)) ∞ id z₀ := contMDiffAt_id
    rw [Bundle.contMDiffAt_totalSpace_iff] at hid
    exact hid.2
  refine (hcc.clm_apply hfst).congr_of_eventuallyEq ?_
  filter_upwards [hnbhd] with z hz
  have h1 := e₀.coordChangeL_apply (R := ℝ) e hz (e₀ z).2
  rw [e₀.symm_apply_apply_mk hz.1 z.2] at h1
  exact h1.symm

end SmoothTrivHelpers

section QuotientBundle

variable {EG HG G : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
  {EK HK K : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK} [TopologicalSpace K] [ChartedSpace HK K]
  {EQ HQ Q : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} [TopologicalSpace Q] [ChartedSpace HQ Q]
  [MulAction G K]
  {q_K : SmoothPrincipalQuotient IG G IK K IQ Q}
  {V : K → Type*} [TopologicalSpace (TotalSpace ℝ V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [FiberBundle ℝ V] [VectorBundle ℝ ℝ V]

variable (act : SmoothLineBundleAction q_K V)

/-- Open trivializing chart domain in `Q` for the quotient line bundle `V / G → Q`. -/
@[expose] def localChartOpen (i : Q) : Set Q :=
  let _ := act
  q_K.trivOpen i ∩ (q_K.localSection i) ⁻¹' (trivializationAt ℝ V (q_K.localSection i i)).baseSet

theorem isOpen_localChartOpen (i : Q) : IsOpen (localChartOpen act i) :=
  (q_K.contMDiffOn_localSection i).continuousOn.isOpen_inter_preimage
    (q_K.isOpen_trivOpen i) (trivializationAt ℝ V (q_K.localSection i i)).open_baseSet

theorem mem_localChartOpen_self (i : Q) : i ∈ localChartOpen act i :=
  ⟨q_K.mem_trivOpen_self i, mem_baseSet_trivializationAt ℝ V (q_K.localSection i i)⟩

private def localFrame (i y : Q) : TotalSpace ℝ V :=
  let _ := act
  ⟨q_K.localSection i y,
    (trivializationAt ℝ V (q_K.localSection i i)).symmₗ ℝ (q_K.localSection i y) 1⟩

/-- Transition scalar `c_{ij}(y) ∈ ℝ` for the quotient line bundle `V / G → Q`. -/
def localCoordChangeScalar (i j y : Q) : ℝ :=
  ((trivializationAt ℝ V (q_K.localSection j j))
    (act.act (q_K.transition i j y) (localFrame act i y))).2

theorem localCoordChangeScalar_eq (i j y : Q) :
    localCoordChangeScalar act i j y =
      ((trivializationAt ℝ V (q_K.localSection j j))
        (act.act (q_K.transition i j y)
          ⟨q_K.localSection i y,
            (trivializationAt ℝ V (q_K.localSection i i)).symmₗ ℝ
              (q_K.localSection i y) 1⟩)).2 := by
  rfl

private theorem act_transition_localFrame {i j y : Q}
    (hi : y ∈ localChartOpen act i) (hj : y ∈ localChartOpen act j) :
    act.act (q_K.transition i j y) (localFrame act i y) =
      ⟨q_K.localSection j y,
        localCoordChangeScalar act i j y •
          (trivializationAt ℝ V (q_K.localSection j j)).symmₗ ℝ (q_K.localSection j y) 1⟩ := by
  let ej := trivializationAt ℝ V (q_K.localSection j j)
  have hproj : (act.act (q_K.transition i j y) (localFrame act i y)).proj =
      q_K.localSection j y := by
    rw [act.proj_act]
    exact q_K.transition_smul_localSection hi.1 hj.1
  have hsrc₁ : act.act (q_K.transition i j y) (localFrame act i y) ∈ ej.source :=
    ej.mem_source.mpr (hproj ▸ hj.2)
  have hsrc₂ : (⟨q_K.localSection j y,
      localCoordChangeScalar act i j y • ej.symmₗ ℝ (q_K.localSection j y) 1⟩ :
      TotalSpace ℝ V) ∈ ej.source :=
    ej.mem_source.mpr hj.2
  apply ej.injOn hsrc₁ hsrc₂
  apply Prod.ext
  · change (ej _).1 = (ej _).1
    rw [ej.coe_fst hsrc₁, ej.coe_fst hsrc₂, hproj]
  · change localCoordChangeScalar act i j y =
      (ej ⟨q_K.localSection j y,
        localCoordChangeScalar act i j y • ej.symmₗ ℝ (q_K.localSection j y) 1⟩).2
    exact (triv_snd_smul_symmₗ_one ej hj.2 (localCoordChangeScalar act i j y)).symm

@[simp] theorem localCoordChangeScalar_self {i y : Q} (hi : y ∈ localChartOpen act i) :
    localCoordChangeScalar act i i y = 1 := by
  unfold localCoordChangeScalar
  rw [q_K.transition_self hi.1, act.one_act]
  exact triv_snd_symmₗ (trivializationAt ℝ V (q_K.localSection i i)) hi.2 1

theorem localCoordChangeScalar_mul {i j l y : Q}
    (hi : y ∈ localChartOpen act i) (hj : y ∈ localChartOpen act j)
    (hl : y ∈ localChartOpen act l) :
    localCoordChangeScalar act j l y * localCoordChangeScalar act i j y =
      localCoordChangeScalar act i l y := by
  have hcomp : act.act (q_K.transition i l y) (localFrame act i y) =
      act.act (q_K.transition j l y) (act.act (q_K.transition i j y) (localFrame act i y)) := by
    rw [← act.mul_act, q_K.transition_mul_transition hi.1 hj.1 hl.1]
  have hproj : q_K.transition j l y • q_K.localSection j y ∈
      (trivializationAt ℝ V (q_K.localSection l l)).baseSet := by
    rw [q_K.transition_smul_localSection hj.1 hl.1]
    exact hl.2
  calc localCoordChangeScalar act j l y * localCoordChangeScalar act i j y
      = localCoordChangeScalar act i j y * localCoordChangeScalar act j l y := mul_comm _ _
    _ = ((trivializationAt ℝ V (q_K.localSection l l))
          (act.act (q_K.transition j l y)
            ⟨q_K.localSection j y,
              localCoordChangeScalar act i j y •
                (trivializationAt ℝ V (q_K.localSection j j)).symmₗ ℝ
                  (q_K.localSection j y) 1⟩)).2 := by
        rw [act.trivialization_act_smul (trivializationAt ℝ V (q_K.localSection l l))
          (q_K.transition j l y) hproj]
        rfl
    _ = ((trivializationAt ℝ V (q_K.localSection l l))
          (act.act (q_K.transition j l y)
            (act.act (q_K.transition i j y) (localFrame act i y)))).2 := by
        rw [act_transition_localFrame act hi hj]
    _ = localCoordChangeScalar act i l y := by
        rw [← hcomp]
        rfl

private theorem contMDiffOn_localFrame [ContMDiffVectorBundle ∞ ℝ V IK] (i : Q) :
    ContMDiffOn IQ (IK.prod 𝓘(ℝ, ℝ)) ∞ (localFrame act i) (localChartOpen act i) := by
  let ei := trivializationAt ℝ V (q_K.localSection i i)
  have : MemTrivializationAtlas ei := inferInstance
  exact (contMDiffOn_mk_symmₗ_one (IK := IK) (V := V) ei).comp
    ((q_K.contMDiffOn_localSection i).mono inter_subset_left) (fun _ hy ↦ hy.2)

theorem contMDiffOn_localCoordChangeScalar [ContMDiffVectorBundle ∞ ℝ V IK] (i j : Q) :
    ContMDiffOn IQ 𝓘(ℝ, ℝ) ∞ (localCoordChangeScalar act i j)
      (localChartOpen act i ∩ localChartOpen act j) := by
  let ej := trivializationAt ℝ V (q_K.localSection j j)
  have : MemTrivializationAtlas ej := inferInstance
  have htrans : ContMDiffOn IQ IG ∞ (q_K.transition i j)
      (localChartOpen act i ∩ localChartOpen act j) :=
    (q_K.contMDiffOn_transition i j).mono fun _ hy ↦ ⟨hy.1.1, hy.2.1⟩
  have hframe : ContMDiffOn IQ (IK.prod 𝓘(ℝ, ℝ)) ∞ (localFrame act i)
      (localChartOpen act i ∩ localChartOpen act j) :=
    (contMDiffOn_localFrame act i).mono inter_subset_left
  have hact : ContMDiffOn IQ (IK.prod 𝓘(ℝ, ℝ)) ∞
      (fun y ↦ act.act (q_K.transition i j y) (localFrame act i y))
      (localChartOpen act i ∩ localChartOpen act j) :=
    act.contMDiff_act.comp_contMDiffOn (htrans.prodMk hframe)
  refine (contMDiffOn_trivialization_snd (IK := IK) (V := V) ej).comp hact ?_
  intro y hy
  change (act.act (q_K.transition i j y) (localFrame act i y)).proj ∈ ej.baseSet
  rw [act.proj_act]
  change q_K.transition i j y • q_K.localSection i y ∈ ej.baseSet
  rw [q_K.transition_smul_localSection hy.1.1 hy.2.1]
  exact hy.2.2

/-- The `VectorBundleCore` of the transparent quotient real line bundle `V / G → Q`. -/
def localQuotientLineCore [ContMDiffVectorBundle ∞ ℝ V IK] : VectorBundleCore ℝ Q ℝ Q where
  baseSet := localChartOpen act
  isOpen_baseSet := isOpen_localChartOpen act
  indexAt := id
  mem_baseSet_at := mem_localChartOpen_self act
  coordChange i j y := localCoordChangeScalar act i j y • ContinuousLinearMap.id ℝ ℝ
  coordChange_self i y hy v := by
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      localCoordChangeScalar_self act hy]
    exact one_mul v
  continuousOn_coordChange i j :=
    (contMDiffOn_localCoordChangeScalar act i j).continuousOn.smul continuousOn_const
  coordChange_comp i j l y hy v := by
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    rw [← mul_assoc, localCoordChangeScalar_mul act hy.1.1 hy.1.2 hy.2]

instance isContMDiff_localQuotientLineCore [ContMDiffVectorBundle ∞ ℝ V IK] :
    (localQuotientLineCore act).IsContMDiff IQ ∞ where
  contMDiffOn_coordChange i j :=
    (contMDiffOn_localCoordChangeScalar act i j).smul contMDiffOn_const

/-- The fibers of the transparent quotient smooth real line bundle `V / G → Q`. -/
abbrev LocalQuotientLine [ContMDiffVectorBundle ∞ ℝ V IK] (y : Q) : Type _ :=
  (localQuotientLineCore act).Fiber y

@[simp] theorem baseSet_localTriv_localQuotientLineCore [ContMDiffVectorBundle ∞ ℝ V IK] (i : Q) :
    ((localQuotientLineCore act).localTriv i).baseSet = localChartOpen act i := by rfl

@[simp] theorem trivializationAt_localQuotientLine [ContMDiffVectorBundle ∞ ℝ V IK] (y : Q) :
    trivializationAt ℝ (LocalQuotientLine act) y = (localQuotientLineCore act).localTriv y := by rfl

theorem localTriv_localQuotientLineCore_eq_mul [ContMDiffVectorBundle ∞ ℝ V IK]
    (i y : Q) (w : LocalQuotientLine act y) :
    (((localQuotientLineCore act).localTriv i) ⟨y, w⟩).2 =
      localCoordChangeScalar act y i y * (((localQuotientLineCore act).localTriv y) ⟨y, w⟩).2 := by
  have hy : y ∈ localChartOpen act y := mem_localChartOpen_self act y
  rw [VectorBundleCore.localTriv_apply, VectorBundleCore.localTriv_apply]
  let a : ℝ := w
  change (localCoordChangeScalar act y i y • ContinuousLinearMap.id ℝ ℝ) a =
    localCoordChangeScalar act y i y *
      (localCoordChangeScalar act y y y • ContinuousLinearMap.id ℝ ℝ) a
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    localCoordChangeScalar_self act hy, one_mul]

end QuotientBundle

section EquivariantSections

variable {EG HG G : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
  {EK HK K : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK} [TopologicalSpace K] [ChartedSpace HK K]
  {EQ HQ Q : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} [TopologicalSpace Q] [ChartedSpace HQ Q]
  [MulAction G K] [ContMDiffConstSMul IK ∞ G K]
  {q_K : SmoothPrincipalQuotient IG G IK K IQ Q}
  {V : K → Type*} [TopologicalSpace (TotalSpace ℝ V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [FiberBundle ℝ V] [VectorBundle ℝ ℝ V]

variable (act : SmoothLineBundleAction q_K V)

/-- Pointwise pushforward of a smooth section `h ∈ Γ(V)` by `g ∈ G`:
`(g • h)(x) = act.actFiber g (g⁻¹ • x) (h (g⁻¹ • x))`. -/
@[expose] def localSectionActionFun (g : G) (h : Cₛ^∞⟮IK; ℝ, V⟯) : Cₛ^∞⟮IK; ℝ, V⟯ where
  toFun x := (smul_inv_smul g x) ▸ act.actFiber g (g⁻¹ • x) (h (g⁻¹ • x))
  contMDiff_toFun := by
    have hmk : (fun x : K ↦ TotalSpace.mk' ℝ x
        ((smul_inv_smul g x) ▸ act.actFiber g (g⁻¹ • x) (h (g⁻¹ • x)))) =
        fun x : K ↦ act.act g ⟨g⁻¹ • x, h (g⁻¹ • x)⟩ := by
      funext x
      have h1 := act.mk_actFiber g (g⁻¹ • x) (h (g⁻¹ • x))
      have h2 := mk_cast_snd (V := V)
        (z := ⟨g • (g⁻¹ • x), act.actFiber g (g⁻¹ • x) (h (g⁻¹ • x))⟩)
        (smul_inv_smul g x)
      exact h2.trans h1
    rw [hmk]
    have hsmul : ContMDiff IK IK ∞ (fun x : K ↦ g⁻¹ • x) := contMDiff_const_smul g⁻¹
    have hcomp : ContMDiff IK (IK.prod 𝓘(ℝ, ℝ)) ∞
        (fun x : K ↦ (⟨g⁻¹ • x, h (g⁻¹ • x)⟩ : TotalSpace ℝ V)) :=
      h.contMDiff.comp hsmul
    exact act.contMDiff_act.comp (contMDiff_const.prodMk hcomp)

@[simp] theorem mk_localSectionActionFun (g : G) (h : Cₛ^∞⟮IK; ℝ, V⟯) (x : K) :
    (⟨x, localSectionActionFun act g h x⟩ : TotalSpace ℝ V) =
      act.act g ⟨g⁻¹ • x, h (g⁻¹ • x)⟩ := by
  have h1 := act.mk_actFiber g (g⁻¹ • x) (h (g⁻¹ • x))
  have h2 := mk_cast_snd (V := V)
    (z := ⟨g • (g⁻¹ • x), act.actFiber g (g⁻¹ • x) (h (g⁻¹ • x))⟩)
    (smul_inv_smul g x)
  exact h2.trans h1

/-- Linear map on smooth sections induced by the local equivariant action of `g : G`. -/
@[expose] def localSectionActionLinear (g : G) :
    Cₛ^∞⟮IK; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮IK; ℝ, V⟯ where
  toFun := localSectionActionFun act g
  map_add' h₁ h₂ := ContMDiffSection.ext fun x ↦ by
    change (smul_inv_smul g x) ▸ act.actFiber g (g⁻¹ • x) (h₁ (g⁻¹ • x) + h₂ (g⁻¹ • x)) = _
    rw [map_add, cast_add]
    rfl
  map_smul' c h := ContMDiffSection.ext fun x ↦ by
    change (smul_inv_smul g x) ▸ act.actFiber g (g⁻¹ • x) (c • h (g⁻¹ • x)) = _
    rw [map_smul, cast_smul]
    rfl

/-- Transparent group homomorphism `localSectionAction : G →* (Γ(V) →ₗ[ℝ] Γ(V))ˣ`. -/
@[expose] def localSectionAction : G →* (Cₛ^∞⟮IK; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮IK; ℝ, V⟯)ˣ where
  toFun g :=
    { val := localSectionActionLinear act g
      inv := localSectionActionLinear act g⁻¹
      val_inv := LinearMap.ext fun h ↦ ContMDiffSection.ext fun x ↦ by
        have h1 : (⟨x, localSectionActionFun act g
            (localSectionActionFun act g⁻¹ h) x⟩ : TotalSpace ℝ V) = ⟨x, h x⟩ := by
          rw [mk_localSectionActionFun, mk_localSectionActionFun, inv_inv, smul_inv_smul,
            act.act_act_inv]
        exact eq_of_heq (TotalSpace.mk.inj h1).2
      inv_val := LinearMap.ext fun h ↦ ContMDiffSection.ext fun x ↦ by
        have h1 : (⟨x, localSectionActionFun act g⁻¹
            (localSectionActionFun act g h) x⟩ : TotalSpace ℝ V) = ⟨x, h x⟩ := by
          rw [mk_localSectionActionFun, mk_localSectionActionFun, inv_inv, inv_smul_smul,
            act.act_inv_act]
        exact eq_of_heq (TotalSpace.mk.inj h1).2 }
  map_one' := Units.ext <| LinearMap.ext fun h ↦ ContMDiffSection.ext fun x ↦ by
    have h1 : (⟨x, localSectionActionFun act 1 h x⟩ : TotalSpace ℝ V) = ⟨x, h x⟩ := by
      rw [mk_localSectionActionFun, inv_one, one_smul, act.one_act]
    exact eq_of_heq (TotalSpace.mk.inj h1).2
  map_mul' g₁ g₂ := Units.ext <| LinearMap.ext fun h ↦ ContMDiffSection.ext fun x ↦ by
    have h1 : (⟨x, localSectionActionFun act (g₁ * g₂) h x⟩ : TotalSpace ℝ V) =
        ⟨x, localSectionActionFun act g₁ (localSectionActionFun act g₂ h) x⟩ := by
      rw [mk_localSectionActionFun, mk_localSectionActionFun, mk_localSectionActionFun,
        mul_inv_rev, mul_smul, act.mul_act]
    exact eq_of_heq (TotalSpace.mk.inj h1).2

@[simp] theorem localSectionAction_apply (g : G) (h : Cₛ^∞⟮IK; ℝ, V⟯) (x : K) :
    (localSectionAction act g : Cₛ^∞⟮IK; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮IK; ℝ, V⟯) h x =
      localSectionActionFun act g h x :=
  rfl

theorem mem_fixedSectionSubmodule_local_iff (h : Cₛ^∞⟮IK; ℝ, V⟯) :
    h ∈ fixedSectionSubmodule (localSectionAction act) ↔
      ∀ (g : G) (x : K), act.act g ⟨x, h x⟩ = ⟨g • x, h (g • x)⟩ := by
  rw [mem_fixedSectionSubmodule]
  constructor
  · intro hh g x
    have hx := congrArg (fun s : Cₛ^∞⟮IK; ℝ, V⟯ ↦ s (g • x)) (hh g)
    change localSectionActionFun act g h (g • x) = h (g • x) at hx
    have h1 := mk_localSectionActionFun act g h (g • x)
    rw [inv_smul_smul] at h1
    exact h1.symm.trans (congrArg (fun v ↦ (⟨g • x, v⟩ : TotalSpace ℝ V)) hx)
  · intro hh g
    refine ContMDiffSection.ext fun x ↦ ?_
    change localSectionActionFun act g h x = h x
    have h1 := mk_localSectionActionFun act g h x
    have h2 := hh g (g⁻¹ • x)
    rw [smul_inv_smul] at h2
    exact eq_of_heq (TotalSpace.mk.inj (h1.trans h2)).2

theorem localSectionAction_smul_function (g : G) (F F_g : C^∞⟮IK, K; ℝ⟯) (h : Cₛ^∞⟮IK; ℝ, V⟯)
    (hF : ∀ x : K, F_g (g • x) = F x) :
    (localSectionAction act g : Cₛ^∞⟮IK; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮IK; ℝ, V⟯) (F • h) =
      F_g • (localSectionAction act g : Cₛ^∞⟮IK; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮IK; ℝ, V⟯) h := by
  refine ContMDiffSection.ext fun x ↦ ?_
  change (smul_inv_smul g x) ▸ act.actFiber g (g⁻¹ • x) ((F • h) (g⁻¹ • x)) =
    (F_g • localSectionActionFun act g h) x
  have hFx : F (g⁻¹ • x) = F_g x := by
    have h1 := hF (g⁻¹ • x)
    rw [smul_inv_smul] at h1
    exact h1.symm
  rw [ContMDiffSection.smul_apply, ContMDiffSection.smul_apply, hFx, map_smul, cast_smul]
  rfl

section Bijection

variable [ContMDiffVectorBundle ∞ ℝ V IK]

private def localDescendEquivariantSection
    (h : fixedSectionSubmodule (localSectionAction act)) :
    Cₛ^∞⟮IQ; ℝ, LocalQuotientLine act⟯ where
  toFun y :=
    ((localQuotientLineCore act).localTriv y).symmₗ ℝ y
      ((trivializationAt ℝ V (q_K.localSection y y)
        ⟨q_K.localSection y y, h.1 (q_K.localSection y y)⟩).2)
  contMDiff_toFun y₀ := by
    rw [Bundle.contMDiffAt_section_iff]
    let e₀ := trivializationAt ℝ V (q_K.localSection y₀ y₀)
    have : MemTrivializationAtlas e₀ := inferInstance
    have hy₀ : y₀ ∈ localChartOpen act y₀ := mem_localChartOpen_self act y₀
    have hnbhd : localChartOpen act y₀ ∈ 𝓝 y₀ := (isOpen_localChartOpen act y₀).mem_nhds hy₀
    have hsmooth : ContMDiffAt IQ 𝓘(ℝ, ℝ) ∞
        (fun y ↦ (e₀ ⟨q_K.localSection y₀ y, h.1 (q_K.localSection y₀ y)⟩).2) y₀ := by
      have hsec_smooth : ContMDiffAt IQ (IK.prod 𝓘(ℝ, ℝ)) ∞
          (fun y ↦ (⟨q_K.localSection y₀ y, h.1 (q_K.localSection y₀ y)⟩ : TotalSpace ℝ V)) y₀ :=
        (h.1.contMDiff _).comp y₀
          ((q_K.contMDiffOn_localSection y₀).contMDiffAt
            ((q_K.isOpen_trivOpen y₀).mem_nhds hy₀.1))
      have hbase_nbhd : π ℝ V ⁻¹' e₀.baseSet ∈
          𝓝 (⟨q_K.localSection y₀ y₀, h.1 (q_K.localSection y₀ y₀)⟩ : TotalSpace ℝ V) :=
        (e₀.open_baseSet.preimage (FiberBundle.continuous_proj ℝ V)).mem_nhds hy₀.2
      have htriv_smooth : ContMDiffAt (IK.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
          (fun z : TotalSpace ℝ V ↦ (e₀ z).2)
          ⟨q_K.localSection y₀ y₀, h.1 (q_K.localSection y₀ y₀)⟩ :=
        (contMDiffOn_trivialization_snd (IK := IK) (V := V) e₀).contMDiffAt hbase_nbhd
      change ContMDiffAt IQ 𝓘(ℝ, ℝ) ∞
        ((fun z : TotalSpace ℝ V ↦ (e₀ z).2) ∘
          fun y ↦ ⟨q_K.localSection y₀ y, h.1 (q_K.localSection y₀ y)⟩) y₀
      exact htriv_smooth.comp y₀ hsec_smooth
    refine hsmooth.congr_of_eventuallyEq ?_
    filter_upwards [hnbhd] with y hy
    let ey := trivializationAt ℝ V (q_K.localSection y y)
    have hy_self : y ∈ localChartOpen act y := mem_localChartOpen_self act y
    have hy_base : y ∈ ((localQuotientLineCore act).localTriv y).baseSet := by
      rw [baseSet_localTriv_localQuotientLineCore]; exact hy_self
    have h1 : (((localQuotientLineCore act).localTriv y₀)
        ⟨y, ((localQuotientLineCore act).localTriv y).symmₗ ℝ y
          ((ey ⟨q_K.localSection y y, h.1 (q_K.localSection y y)⟩).2)⟩).2 =
        localCoordChangeScalar act y y₀ y *
          ((ey ⟨q_K.localSection y y, h.1 (q_K.localSection y y)⟩).2) := by
      rw [localTriv_localQuotientLineCore_eq_mul act y₀ y,
        triv_snd_symmₗ ((localQuotientLineCore act).localTriv y) hy_base]
    change (trivializationAt ℝ (LocalQuotientLine act) y₀
        ⟨y, ((localQuotientLineCore act).localTriv y).symmₗ ℝ y
          ((ey ⟨q_K.localSection y y, h.1 (q_K.localSection y y)⟩).2)⟩).2 = _
    rw [trivializationAt_localQuotientLine, h1]
    have heqv := (mem_fixedSectionSubmodule_local_iff act h.1).mp h.2 (q_K.transition y y₀ y)
      (q_K.localSection y y)
    have htr : q_K.transition y y₀ y • q_K.localSection y y = q_K.localSection y₀ y :=
      q_K.transition_smul_localSection hy_self.1 hy.1
    have hsec_eq : h.1 (q_K.localSection y y) =
        ((ey ⟨q_K.localSection y y, h.1 (q_K.localSection y y)⟩).2) •
          ey.symmₗ ℝ (q_K.localSection y y) 1 :=
      (triv_snd_smul_symmₗ_one_eq ey hy_self.2 (h.1 (q_K.localSection y y))).symm
    have hact_eq : act.act (q_K.transition y y₀ y)
        ⟨q_K.localSection y y, h.1 (q_K.localSection y y)⟩ =
        ⟨q_K.localSection y₀ y, h.1 (q_K.localSection y₀ y)⟩ := by
      rw [heqv]
      exact congrArg (fun x ↦ (⟨x, h.1 x⟩ : TotalSpace ℝ V)) htr
    have hproj_mem : q_K.transition y y₀ y • q_K.localSection y y ∈ e₀.baseSet := htr ▸ hy.2
    calc localCoordChangeScalar act y y₀ y *
            (ey ⟨q_K.localSection y y, h.1 (q_K.localSection y y)⟩).2
        = (ey ⟨q_K.localSection y y, h.1 (q_K.localSection y y)⟩).2 *
            localCoordChangeScalar act y y₀ y := mul_comm _ _
      _ = (e₀ (act.act (q_K.transition y y₀ y)
            ⟨q_K.localSection y y,
              ((ey ⟨q_K.localSection y y, h.1 (q_K.localSection y y)⟩).2) •
                ey.symmₗ ℝ (q_K.localSection y y) 1⟩)).2 := by
          rw [act.trivialization_act_smul e₀ (q_K.transition y y₀ y) hproj_mem]
          rfl
      _ = (e₀ (act.act (q_K.transition y y₀ y)
            ⟨q_K.localSection y y, h.1 (q_K.localSection y y)⟩)).2 := by
          rw [← hsec_eq]
      _ = (e₀ ⟨q_K.localSection y₀ y, h.1 (q_K.localSection y₀ y)⟩).2 := by
          rw [hact_eq]

private def liftTotal (s : Cₛ^∞⟮IQ; ℝ, LocalQuotientLine act⟯) (x : K) : TotalSpace ℝ V :=
  act.act (q_K.localCoord (q_K.proj x) x)
    ⟨q_K.localSection (q_K.proj x) (q_K.proj x),
      (((localQuotientLineCore act).localTriv (q_K.proj x)) ⟨q_K.proj x, s (q_K.proj x)⟩).2 •
        (trivializationAt ℝ V (q_K.localSection (q_K.proj x) (q_K.proj x))).symmₗ ℝ
          (q_K.localSection (q_K.proj x) (q_K.proj x)) 1⟩

omit [ContMDiffConstSMul IK ∞ G K] in
private theorem liftTotal_proj (s : Cₛ^∞⟮IQ; ℝ, LocalQuotientLine act⟯) (x : K) :
    (liftTotal act s x).proj = x := by
  unfold liftTotal
  rw [act.proj_act]
  exact q_K.localCoord_smul_localSection (q_K.proj x) (q_K.mem_trivOpen_self (q_K.proj x))

omit [ContMDiffConstSMul IK ∞ G K] in
private theorem liftTotal_eq_in_chart (s : Cₛ^∞⟮IQ; ℝ, LocalQuotientLine act⟯)
    {y₀ : Q} {x : K} (hx : q_K.proj x ∈ localChartOpen act y₀) :
    liftTotal act s x =
      act.act (q_K.localCoord y₀ x)
        ⟨q_K.localSection y₀ (q_K.proj x),
          (((localQuotientLineCore act).localTriv y₀) ⟨q_K.proj x, s (q_K.proj x)⟩).2 •
            (trivializationAt ℝ V (q_K.localSection y₀ y₀)).symmₗ ℝ
              (q_K.localSection y₀ (q_K.proj x)) 1⟩ := by
  let y := q_K.proj x
  let e₀ := trivializationAt ℝ V (q_K.localSection y₀ y₀)
  let ey := trivializationAt ℝ V (q_K.localSection y y)
  have hy_self : y ∈ localChartOpen act y := mem_localChartOpen_self act y
  have hlc : q_K.localCoord y x = q_K.localCoord y₀ x * q_K.transition y y₀ y :=
    q_K.localCoord_eq_mul_transition hy_self.1 hx.1
  unfold liftTotal
  rw [hlc, act.mul_act]
  congr 1
  have ha₀ : (((localQuotientLineCore act).localTriv y₀) ⟨y, s y⟩).2 =
      localCoordChangeScalar act y y₀ y * (((localQuotientLineCore act).localTriv y) ⟨y, s y⟩).2 :=
    localTriv_localQuotientLineCore_eq_mul act y₀ y (s y)
  have hproj : q_K.transition y y₀ y • q_K.localSection y y = q_K.localSection y₀ y :=
    q_K.transition_smul_localSection hy_self.1 hx.1
  have hsrc₁ : act.act (q_K.transition y y₀ y)
      ⟨q_K.localSection y y,
        (((localQuotientLineCore act).localTriv y) ⟨y, s y⟩).2 •
          ey.symmₗ ℝ (q_K.localSection y y) 1⟩ ∈ e₀.source := by
    rw [e₀.mem_source, act.proj_act]
    exact hproj.symm ▸ hx.2
  have hsrc₂ : (⟨q_K.localSection y₀ y,
      (((localQuotientLineCore act).localTriv y₀) ⟨y, s y⟩).2 •
        e₀.symmₗ ℝ (q_K.localSection y₀ y) 1⟩ : TotalSpace ℝ V) ∈ e₀.source :=
    e₀.mem_source.mpr hx.2
  apply e₀.injOn hsrc₁ hsrc₂
  apply Prod.ext
  · change (e₀ _).1 = (e₀ _).1
    rw [e₀.coe_fst hsrc₁, e₀.coe_fst hsrc₂, act.proj_act]
    exact hproj
  · change (e₀ (act.act (q_K.transition y y₀ y)
        ⟨q_K.localSection y y,
          (((localQuotientLineCore act).localTriv y) ⟨y, s y⟩).2 •
            ey.symmₗ ℝ (q_K.localSection y y) 1⟩)).2 =
      (e₀ ⟨q_K.localSection y₀ y,
        (((localQuotientLineCore act).localTriv y₀) ⟨y, s y⟩).2 •
          e₀.symmₗ ℝ (q_K.localSection y₀ y) 1⟩).2
    rw [act.trivialization_act_smul e₀ (q_K.transition y y₀ y) (hproj ▸ hx.2),
      triv_snd_smul_symmₗ_one e₀ hx.2, ha₀, mul_comm]
    rfl

private def localLiftToEquivariantSection (s : Cₛ^∞⟮IQ; ℝ, LocalQuotientLine act⟯) :
    fixedSectionSubmodule (localSectionAction act) :=
  ⟨⟨fun x ↦ liftTotal_proj act s x ▸ (liftTotal act s x).2, by
    intro x₀
    have hmk : (fun x : K ↦ TotalSpace.mk' ℝ x
        (liftTotal_proj act s x ▸ (liftTotal act s x).2)) = liftTotal act s := by
      funext x
      exact mk_cast_snd (liftTotal_proj act s x)
    rw [hmk]
    let y₀ := q_K.proj x₀
    let e₀ := trivializationAt ℝ V (q_K.localSection y₀ y₀)
    have hy₀ : y₀ ∈ localChartOpen act y₀ := mem_localChartOpen_self act y₀
    have hU : q_K.proj ⁻¹' localChartOpen act y₀ ∈ 𝓝 x₀ :=
      ((isOpen_localChartOpen act y₀).preimage q_K.contMDiff_proj.continuous).mem_nhds hy₀
    have hcoord_smooth : ContMDiffAt IK IG ∞ (q_K.localCoord y₀) x₀ :=
      (q_K.contMDiffOn_localCoord y₀).contMDiffAt
        (((q_K.isOpen_trivOpen y₀).preimage q_K.contMDiff_proj.continuous).mem_nhds hy₀.1)
    have hvec_smooth : ContMDiffAt IK (IK.prod 𝓘(ℝ, ℝ)) ∞
        (fun x : K ↦ (⟨q_K.localSection y₀ (q_K.proj x),
          (((localQuotientLineCore act).localTriv y₀) ⟨q_K.proj x, s (q_K.proj x)⟩).2 •
            e₀.symmₗ ℝ (q_K.localSection y₀ (q_K.proj x)) 1⟩ : TotalSpace ℝ V)) x₀ := by
      rw [Bundle.contMDiffAt_totalSpace_iff]
      have hsec_smooth : ContMDiffAt IK IK ∞ (fun x ↦ q_K.localSection y₀ (q_K.proj x)) x₀ :=
        ((q_K.contMDiffOn_localSection y₀).contMDiffAt
          ((q_K.isOpen_trivOpen y₀).mem_nhds hy₀.1)).comp x₀ (q_K.contMDiff_proj x₀)
      refine ⟨hsec_smooth, ?_⟩
      have hs_smooth : ContMDiffAt IK 𝓘(ℝ, ℝ) ∞
          (fun x ↦ (((localQuotientLineCore act).localTriv y₀)
            ⟨q_K.proj x, s (q_K.proj x)⟩).2) x₀ := by
        have hs := s.contMDiff y₀
        rw [Bundle.contMDiffAt_section_iff] at hs
        have hs' : ContMDiffAt IQ 𝓘(ℝ, ℝ) ∞
            (fun y ↦ (((localQuotientLineCore act).localTriv y₀) ⟨y, s y⟩).2) y₀ := by
          simpa only [trivializationAt_localQuotientLine] using hs
        exact hs'.comp x₀ (q_K.contMDiff_proj x₀)
      refine hs_smooth.congr_of_eventuallyEq ?_
      filter_upwards [hU] with x hx
      change (e₀ ⟨q_K.localSection y₀ (q_K.proj x),
          (((localQuotientLineCore act).localTriv y₀) ⟨q_K.proj x, s (q_K.proj x)⟩).2 •
            e₀.symmₗ ℝ (q_K.localSection y₀ (q_K.proj x)) 1⟩).2 = _
      exact triv_snd_smul_symmₗ_one e₀ hx.2 _
    have hact_smooth : ContMDiffAt IK (IK.prod 𝓘(ℝ, ℝ)) ∞
        (fun x : K ↦ act.act (q_K.localCoord y₀ x)
          ⟨q_K.localSection y₀ (q_K.proj x),
            (((localQuotientLineCore act).localTriv y₀) ⟨q_K.proj x, s (q_K.proj x)⟩).2 •
              e₀.symmₗ ℝ (q_K.localSection y₀ (q_K.proj x)) 1⟩) x₀ :=
      (act.contMDiff_act _).comp x₀ (hcoord_smooth.prodMk hvec_smooth)
    refine hact_smooth.congr_of_eventuallyEq ?_
    filter_upwards [hU] with x hx
    exact liftTotal_eq_in_chart act s hx⟩, by
    rw [mem_fixedSectionSubmodule_local_iff]
    intro g x
    have hmk₁ : (⟨x, liftTotal_proj act s x ▸ (liftTotal act s x).2⟩ : TotalSpace ℝ V) =
        liftTotal act s x := mk_cast_snd (liftTotal_proj act s x)
    have hmk₂ : (⟨g • x, liftTotal_proj act s (g • x) ▸
        (liftTotal act s (g • x)).2⟩ : TotalSpace ℝ V) = liftTotal act s (g • x) :=
      mk_cast_snd (liftTotal_proj act s (g • x))
    change act.act g ⟨x, liftTotal_proj act s x ▸ (liftTotal act s x).2⟩ =
      ⟨g • x, liftTotal_proj act s (g • x) ▸ (liftTotal act s (g • x)).2⟩
    rw [hmk₁, hmk₂]
    have hgx : q_K.proj (g • x) ∈ localChartOpen act (q_K.proj x) := by
      rw [q_K.proj_smul]; exact mem_localChartOpen_self act (q_K.proj x)
    rw [liftTotal_eq_in_chart act s hgx]
    unfold liftTotal
    rw [← act.mul_act,
      q_K.localCoord_smul (q_K.proj x) g (q_K.mem_trivOpen_self (q_K.proj x))]
    have hpair : (⟨q_K.localSection (q_K.proj x) (q_K.proj (g • x)),
        (((localQuotientLineCore act).localTriv (q_K.proj x))
          ⟨q_K.proj (g • x), s (q_K.proj (g • x))⟩).2 •
        (trivializationAt ℝ V (q_K.localSection (q_K.proj x) (q_K.proj x))).symmₗ ℝ
          (q_K.localSection (q_K.proj x) (q_K.proj (g • x))) 1⟩ : TotalSpace ℝ V) =
        ⟨q_K.localSection (q_K.proj x) (q_K.proj x),
          (((localQuotientLineCore act).localTriv (q_K.proj x)) ⟨q_K.proj x, s (q_K.proj x)⟩).2 •
            (trivializationAt ℝ V (q_K.localSection (q_K.proj x) (q_K.proj x))).symmₗ ℝ
              (q_K.localSection (q_K.proj x) (q_K.proj x)) 1⟩ :=
      congrArg (fun y ↦ (⟨q_K.localSection (q_K.proj x) y,
          (((localQuotientLineCore act).localTriv (q_K.proj x)) ⟨y, s y⟩).2 •
            (trivializationAt ℝ V (q_K.localSection (q_K.proj x) (q_K.proj x))).symmₗ ℝ
              (q_K.localSection (q_K.proj x) y) 1⟩ : TotalSpace ℝ V)) (q_K.proj_smul g x)
    rw [hpair]⟩

private theorem mk_localLiftToEquivariantSection
    (s : Cₛ^∞⟮IQ; ℝ, LocalQuotientLine act⟯) (x : K) :
    (⟨x, (localLiftToEquivariantSection act s).1 x⟩ : TotalSpace ℝ V) = liftTotal act s x :=
  mk_cast_snd (liftTotal_proj act s x)

/-- Transparent `EquivariantLineBundleQuotient` of a smooth line-bundle `G`-representation. -/
def localToEquivariantLineBundleQuotient :
    EquivariantLineBundleQuotient q_K V (LocalQuotientLine act) where
  sectionAction := localSectionAction act
  sectionAction_smul_function := localSectionAction_smul_function act
  equivariantSectionsEquiv :=
    { toFun := localDescendEquivariantSection act
      invFun := localLiftToEquivariantSection act
      left_inv := fun h ↦ Subtype.ext <| ContMDiffSection.ext fun x ↦ by
        have hmk := mk_localLiftToEquivariantSection act
          (localDescendEquivariantSection act h) x
        let y := q_K.proj x
        let ey := trivializationAt ℝ V (q_K.localSection y y)
        have hy : y ∈ localChartOpen act y := mem_localChartOpen_self act y
        have hy_base : y ∈ ((localQuotientLineCore act).localTriv y).baseSet := by
          rw [baseSet_localTriv_localQuotientLineCore]; exact hy
        have hcoord : (((localQuotientLineCore act).localTriv y)
              ⟨y, localDescendEquivariantSection act h y⟩).2 =
            (ey ⟨q_K.localSection y y, h.1 (q_K.localSection y y)⟩).2 :=
          triv_snd_symmₗ ((localQuotientLineCore act).localTriv y) hy_base _
        have hsec : ((ey ⟨q_K.localSection y y, h.1 (q_K.localSection y y)⟩).2) •
            ey.symmₗ ℝ (q_K.localSection y y) 1 = h.1 (q_K.localSection y y) :=
          triv_snd_smul_symmₗ_one_eq ey hy.2 (h.1 (q_K.localSection y y))
        have heqv := (mem_fixedSectionSubmodule_local_iff act h.1).mp h.2
          (q_K.localCoord y x) (q_K.localSection y y)
        have hback : q_K.localCoord y x • q_K.localSection y y = x :=
          q_K.localCoord_smul_localSection y hy.1
        have htot : liftTotal act (localDescendEquivariantSection act h) x = ⟨x, h.1 x⟩ := by
          unfold liftTotal
          change act.act (q_K.localCoord y x)
              ⟨q_K.localSection y y,
                (((localQuotientLineCore act).localTriv y)
                  ⟨y, localDescendEquivariantSection act h y⟩).2 •
                  ey.symmₗ ℝ (q_K.localSection y y) 1⟩ = ⟨x, h.1 x⟩
          rw [hcoord, hsec, heqv]
          exact congrArg (fun k ↦ (⟨k, h.1 k⟩ : TotalSpace ℝ V)) hback
        exact eq_of_heq (TotalSpace.mk.inj (hmk.trans htot)).2
      right_inv := fun s ↦ ContMDiffSection.ext fun y ↦ by
        let ey := trivializationAt ℝ V (q_K.localSection y y)
        have hy : y ∈ localChartOpen act y := mem_localChartOpen_self act y
        have hy_base : y ∈ ((localQuotientLineCore act).localTriv y).baseSet := by
          rw [baseSet_localTriv_localQuotientLineCore]; exact hy
        have hproj : q_K.proj (q_K.localSection y y) = y := q_K.proj_localSection hy.1
        have hmk := mk_localLiftToEquivariantSection act s (q_K.localSection y y)
        have hval : (ey ⟨q_K.localSection y y,
              (localLiftToEquivariantSection act s).1 (q_K.localSection y y)⟩).2 =
            (((localQuotientLineCore act).localTriv y) ⟨y, s y⟩).2 := by
          have hmem : q_K.proj (q_K.localSection y y) ∈ localChartOpen act y := by
            rw [hproj]; exact hy
          rw [hmk, liftTotal_eq_in_chart act s hmem,
            q_K.localCoord_localSection y hy.1, act.one_act]
          have hpair : (⟨q_K.localSection y (q_K.proj (q_K.localSection y y)),
              (((localQuotientLineCore act).localTriv y)
                ⟨q_K.proj (q_K.localSection y y), s (q_K.proj (q_K.localSection y y))⟩).2 •
              ey.symmₗ ℝ (q_K.localSection y (q_K.proj (q_K.localSection y y))) 1⟩ :
              TotalSpace ℝ V) =
              ⟨q_K.localSection y y,
                (((localQuotientLineCore act).localTriv y) ⟨y, s y⟩).2 •
                  ey.symmₗ ℝ (q_K.localSection y y) 1⟩ :=
            congrArg (fun z ↦ (⟨q_K.localSection y z,
                (((localQuotientLineCore act).localTriv y) ⟨z, s z⟩).2 •
                  ey.symmₗ ℝ (q_K.localSection y z) 1⟩ : TotalSpace ℝ V)) hproj
          rw [hpair, triv_snd_smul_symmₗ_one ey hy.2]
        change ((localQuotientLineCore act).localTriv y).symmₗ ℝ y
            ((ey ⟨q_K.localSection y y,
              (localLiftToEquivariantSection act s).1 (q_K.localSection y y)⟩).2) = s y
        rw [hval, triv_symmₗ_snd ((localQuotientLineCore act).localTriv y) hy_base (s y)]
      map_add' := fun h₁ h₂ ↦ ContMDiffSection.ext fun y ↦ by
        let ey := trivializationAt ℝ V (q_K.localSection y y)
        have hy : y ∈ localChartOpen act y := mem_localChartOpen_self act y
        change ((localQuotientLineCore act).localTriv y).symmₗ ℝ y
            ((ey ⟨q_K.localSection y y,
              h₁.1 (q_K.localSection y y) + h₂.1 (q_K.localSection y y)⟩).2) = _
        rw [(ey.linear ℝ hy.2).map_add, map_add]
        rfl
      map_smul' := fun c h ↦ ContMDiffSection.ext fun y ↦ by
        let ey := trivializationAt ℝ V (q_K.localSection y y)
        have hy : y ∈ localChartOpen act y := mem_localChartOpen_self act y
        change ((localQuotientLineCore act).localTriv y).symmₗ ℝ y
            ((ey ⟨q_K.localSection y y, c • h.1 (q_K.localSection y y)⟩).2) = _
        rw [(ey.linear ℝ hy.2).map_smul, map_smul]
        rfl }
  symm_smul_basic := fun f s ↦ ContMDiffSection.ext fun x ↦ by
    have h1 := mk_localLiftToEquivariantSection act (f • s) x
    have h2 := mk_localLiftToEquivariantSection act s x
    let y := q_K.proj x
    let ey := trivializationAt ℝ V (q_K.localSection y y)
    have hy : y ∈ localChartOpen act y := mem_localChartOpen_self act y
    have hy_base : y ∈ ((localQuotientLineCore act).localTriv y).baseSet := by
      rw [baseSet_localTriv_localQuotientLineCore]; exact hy
    have hcoord : (((localQuotientLineCore act).localTriv y) ⟨y, (f • s) y⟩).2 =
        f y * (((localQuotientLineCore act).localTriv y) ⟨y, s y⟩).2 := by
      rw [ContMDiffSection.smul_apply]
      simpa only [smul_eq_mul] using
        (((localQuotientLineCore act).localTriv y).linear ℝ hy_base).map_smul (f y) (s y)
    have htot : liftTotal act (f • s) x =
        ⟨x, f y • (localLiftToEquivariantSection act s).1 x⟩ := by
      unfold liftTotal
      change act.act (q_K.localCoord y x)
          ⟨q_K.localSection y y,
            (((localQuotientLineCore act).localTriv y) ⟨y, (f • s) y⟩).2 •
              ey.symmₗ ℝ (q_K.localSection y y) 1⟩ =
        ⟨x, f y • (localLiftToEquivariantSection act s).1 x⟩
      rw [hcoord, mul_smul, ← act.mk_actFiber, map_smul]
      have hback : q_K.localCoord y x • q_K.localSection y y = x :=
        q_K.localCoord_smul_localSection y hy.1
      have hfiber : act.actFiber (q_K.localCoord y x) (q_K.localSection y y)
          ((((localQuotientLineCore act).localTriv y) ⟨y, s y⟩).2 •
            ey.symmₗ ℝ (q_K.localSection y y) 1) =
          hback.symm ▸ (localLiftToEquivariantSection act s).1 x := by
        have hl := (act.mk_actFiber (q_K.localCoord y x) (q_K.localSection y y) _).trans h2.symm
        have hr := mk_cast_snd (V := V)
          (z := ⟨x, (localLiftToEquivariantSection act s).1 x⟩) hback.symm
        exact eq_of_heq (TotalSpace.mk.inj (hl.trans hr.symm)).2
      rw [hfiber, ← cast_smul hback.symm]
      exact mk_cast_snd (V := V)
        (z := ⟨x, f y • (localLiftToEquivariantSection act s).1 x⟩) hback.symm
    have hfinal := h1.trans htot
    rw [ContMDiffSection.smul_apply, ContMDiffMap.comp_apply, q_K.projMap_apply]
    change (localLiftToEquivariantSection act (f • s)).1 x =
      f y • (localLiftToEquivariantSection act s).1 x
    exact eq_of_heq (TotalSpace.mk.inj hfinal).2
  symm_apply_eq_zero_iff := fun s x ↦ by
    let y := q_K.proj x
    let ey := trivializationAt ℝ V (q_K.localSection y y)
    have hy : y ∈ localChartOpen act y := mem_localChartOpen_self act y
    have hy_base : y ∈ ((localQuotientLineCore act).localTriv y).baseSet := by
      rw [baseSet_localTriv_localQuotientLineCore]; exact hy
    have hmk := mk_localLiftToEquivariantSection act s x
    have hback : q_K.localCoord y x • q_K.localSection y y = x :=
      q_K.localCoord_smul_localSection y hy.1
    have hEq : (⟨x, (localLiftToEquivariantSection act s).1 x⟩ : TotalSpace ℝ V) =
        ⟨q_K.localCoord y x • q_K.localSection y y,
          act.actFiber (q_K.localCoord y x) (q_K.localSection y y)
            ((((localQuotientLineCore act).localTriv y) ⟨y, s y⟩).2 •
              ey.symmₗ ℝ (q_K.localSection y y) 1)⟩ :=
      hmk.trans (act.mk_actFiber _ _ _).symm
    have hne_frame : ey.symmₗ ℝ (q_K.localSection y y) 1 ≠ 0 := by
      intro h0
      have h1 := triv_snd_symmₗ ey hy.2 1
      rw [h0, triv_snd_zero ey hy.2] at h1
      exact zero_ne_one h1
    change (localLiftToEquivariantSection act s).1 x = 0 ↔ s (q_K.proj x) = 0
    constructor
    · intro h0
      have hzero : act.actFiber (q_K.localCoord y x) (q_K.localSection y y)
          ((((localQuotientLineCore act).localTriv y) ⟨y, s y⟩).2 •
            ey.symmₗ ℝ (q_K.localSection y y) 1) = 0 := by
        rw [h0] at hEq
        exact (eq_of_heq (TotalSpace.mk.inj
          ((mk_zero_eq_of_eq (V := V) hback).trans hEq)).2).symm
      have hsmul0 := (act.actFiber_eq_zero_iff _ _ _).mp hzero
      have ha0 : (((localQuotientLineCore act).localTriv y) ⟨y, s y⟩).2 = 0 :=
        (smul_eq_zero.mp hsmul0).resolve_right hne_frame
      have hsym := triv_symmₗ_snd ((localQuotientLineCore act).localTriv y) hy_base (s y)
      rw [ha0, map_zero] at hsym
      exact hsym.symm
    · intro h0
      have ha0 : (((localQuotientLineCore act).localTriv y) ⟨y, s y⟩).2 = 0 := by
        rw [h0]
        exact triv_snd_zero ((localQuotientLineCore act).localTriv y) hy_base
      rw [ha0, zero_smul, map_zero] at hEq
      exact eq_of_heq (TotalSpace.mk.inj (hEq.trans (mk_zero_eq_of_eq (V := V) hback))).2

@[simp] theorem localToEquivariantLineBundleQuotient_sectionAction :
    (localToEquivariantLineBundleQuotient act).sectionAction = localSectionAction act := by
  rfl

@[simp] theorem localToEquivariantLineBundleQuotient_liftSection_localSection
    (s : Cₛ^∞⟮IQ; ℝ, LocalQuotientLine act⟯) (y : Q) :
    ((trivializationAt ℝ V (q_K.localSection y y))
      ⟨q_K.localSection y y,
        ((localToEquivariantLineBundleQuotient act).liftSection s) (q_K.localSection y y)⟩).2 =
      (((localQuotientLineCore act).localTriv y) ⟨y, s y⟩).2 := by
  rw [EquivariantLineBundleQuotient.liftSection_def]
  change ((trivializationAt ℝ V (q_K.localSection y y))
      ⟨q_K.localSection y y, (localLiftToEquivariantSection act s).1 (q_K.localSection y y)⟩).2 = _
  let ey := trivializationAt ℝ V (q_K.localSection y y)
  have hy : y ∈ localChartOpen act y := mem_localChartOpen_self act y
  have hproj : q_K.proj (q_K.localSection y y) = y := q_K.proj_localSection hy.1
  have hmk := mk_localLiftToEquivariantSection act s (q_K.localSection y y)
  have hmem : q_K.proj (q_K.localSection y y) ∈ localChartOpen act y := by
    rw [hproj]; exact hy
  rw [hmk, liftTotal_eq_in_chart act s hmem, q_K.localCoord_localSection y hy.1, act.one_act]
  have hpair : (⟨q_K.localSection y (q_K.proj (q_K.localSection y y)),
      (((localQuotientLineCore act).localTriv y)
        ⟨q_K.proj (q_K.localSection y y), s (q_K.proj (q_K.localSection y y))⟩).2 •
      ey.symmₗ ℝ (q_K.localSection y (q_K.proj (q_K.localSection y y))) 1⟩ :
      TotalSpace ℝ V) =
      ⟨q_K.localSection y y,
        (((localQuotientLineCore act).localTriv y) ⟨y, s y⟩).2 •
          ey.symmₗ ℝ (q_K.localSection y y) 1⟩ :=
    congrArg (fun z ↦ (⟨q_K.localSection y z,
        (((localQuotientLineCore act).localTriv y) ⟨z, s z⟩).2 •
          ey.symmₗ ℝ (q_K.localSection y z) 1⟩ : TotalSpace ℝ V)) hproj
  rw [hpair, triv_snd_smul_symmₗ_one ey hy.2]

end Bijection

end EquivariantSections

end SmoothActionQuotient

end Papers.arxiv_2307_04177
