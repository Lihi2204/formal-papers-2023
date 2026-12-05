module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kapovich, Bernhard Leeb, "Domains
   of discontinuity of Lorentzian affine group actions", arXiv:2301.03707,
   https://arxiv.org/abs/2301.03707. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_03707.SchubertCell
public import Papers.arxiv_2301_03707.Thickening

/-!
# Central Dilations, Horoball Stabilizer Decomposition, and $\tau_{\mathrm{mod}}$-Regularity

This module formalizes central Levi dilations, the semidirect product decomposition
$G'_L = U \rtimes O(q')$ of the horoball stabilizer, $\tau_{\mathrm{mod}}$-convergence,
$\tau_{\mathrm{mod}}$-regularity, and the $\tau_{\mathrm{mod}}$-limit set
$\Lambda_{\tau_{\mathrm{mod}}}(\Gamma)$ of subgroups $\Gamma \le O(V, q)$, the inclusion
$\Lambda_{\tau_{\mathrm{mod}}}(\Gamma) \subseteq Q_L$ for $\Gamma \le G'_L$ (together with a
parabolic counterexample for $\Gamma \le P_L$), and proper discontinuity on
$\mathrm{F}_1 \setminus \mathrm{Th}(\Lambda_{\tau_{\mathrm{mod}}}(\Gamma))$ from Michael
Kapovich and Bernhard Leeb, *Domains of discontinuity of Lorentzian affine group actions*
(`arXiv:2301.03707v1`).
-/

public section

namespace Papers.arxiv_2301_03707

open Set Topology Filter
open scoped LinearAlgebra.Projectivization

/-! ### 1. Bilinear Coordinate Extraction and Central Dilation -/

/-- Dual coordinate vector $w_k \in V$ satisfying $\langle w_k, v \rangle = v_k$. -/
noncomputable def coordDualVec (n : ℕ) (k : CoordIdx n) : AmbientSpace n :=
  match k with
  | Sum.inl 0 => EuclideanSpace.single (idxY1 n) 2
  | Sum.inl 1 => EuclideanSpace.single (idxX1 n) 2
  | Sum.inr (Sum.inl 0) => EuclideanSpace.single (idxY2 n) 2
  | Sum.inr (Sum.inl 1) => EuclideanSpace.single (idxX2 n) 2
  | Sum.inr (Sum.inr i) => EuclideanSpace.single (idxZ n i) 1

@[simp]
theorem bilinForm_coordDualVec (n : ℕ) (k : CoordIdx n) (v : AmbientSpace n) :
    bilinForm n (coordDualVec n k) v = v k := by
  rcases k with (i | (i | i))
  · fin_cases i <;> (dsimp only [coordDualVec]; rw [bilinForm_apply]; simp)
  · fin_cases i <;> (dsimp only [coordDualVec]; rw [bilinForm_apply]; simp)
  · dsimp only [coordDualVec]; rw [bilinForm_apply]
    have h1 : idxX1 n ≠ idxZ n i := fun h ↦ by cases h
    have h2 : idxY1 n ≠ idxZ n i := fun h ↦ by cases h
    have h3 : idxX2 n ≠ idxZ n i := fun h ↦ by cases h
    have h4 : idxY2 n ≠ idxZ n i := fun h ↦ by cases h
    have hinj : ∀ j : Fin n, idxZ n j = idxZ n i ↔ j = i := fun j ↦
      ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ rfl⟩
    simp [h1, h2, h3, h4, hinj]

private theorem sum_single_eq (n : ℕ) (v : AmbientSpace n) :
    ∑ k : CoordIdx n, v k • EuclideanSpace.single k (1 : ℝ) = v := by
  simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
    (EuclideanSpace.basisFun (CoordIdx n) ℝ).sum_repr v

private theorem tendsto_finset_sum' {α ι M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {l : Filter α} (s : Finset ι) {f : ι → α → M} {a : ι → M}
    (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- Weak convergence against all vectors under the nondegenerate bilinear form implies strong
convergence in $V$. -/
theorem tendsto_of_tendsto_bilinForm {n : ℕ} {α : Type*} {l : Filter α}
    {f : α → AmbientSpace n} {v₀ : AmbientSpace n}
    (h : ∀ w : AmbientSpace n,
      Tendsto (fun a ↦ bilinForm n w (f a)) l (𝓝 (bilinForm n w v₀))) :
    Tendsto f l (𝓝 v₀) := by
  have hsum := tendsto_finset_sum' (Finset.univ : Finset (CoordIdx n))
    fun k _ ↦ (h (coordDualVec n k)).smul_const (EuclideanSpace.single k (1 : ℝ))
  simpa only [bilinForm_coordDualVec, sum_single_eq] using hsum

private theorem tendsto_smul_linear_of_basis {n : ℕ} {g : ℕ → OrthogonalGroup n} {c : ℕ → ℝ}
    {u_p u_m : AmbientSpace n}
    (hbasis : ∀ i : CoordIdx n,
      Tendsto (fun k ↦ c k • (g k).1 (EuclideanSpace.single i (1 : ℝ))) atTop
        (𝓝 (bilinForm n u_m (EuclideanSpace.single i (1 : ℝ)) • u_p)))
    {v : ℕ → AmbientSpace n} {v₀ : AmbientSpace n} (hv : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun k ↦ c k • (g k).1 (v k)) atTop (𝓝 (bilinForm n u_m v₀ • u_p)) := by
  have hcoord : ∀ i : CoordIdx n, Tendsto (fun k ↦ v k i) atTop (𝓝 (v₀ i)) := fun i ↦
    ((EuclideanSpace.proj i).continuous.tendsto v₀).comp hv
  have hsum := tendsto_finset_sum' (Finset.univ : Finset (CoordIdx n))
    fun i _ ↦ (hcoord i).smul (hbasis i)
  have h_lhs : ∀ k, ∑ i : CoordIdx n,
      v k i • (c k • (g k).1 (EuclideanSpace.single i (1 : ℝ))) = c k • (g k).1 (v k) := fun k ↦ by
    calc
      ∑ i : CoordIdx n, v k i • (c k • (g k).1 (EuclideanSpace.single i (1 : ℝ)))
          = c k • (g k).1 (∑ i : CoordIdx n, v k i • EuclideanSpace.single i (1 : ℝ)) := by
            rw [map_sum, Finset.smul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_comm]
      _ = c k • (g k).1 (v k) := by rw [sum_single_eq]
  have h_rhs : ∑ i : CoordIdx n,
      v₀ i • (bilinForm n u_m (EuclideanSpace.single i (1 : ℝ)) • u_p) =
      bilinForm n u_m v₀ • u_p := by
    calc
      ∑ i : CoordIdx n, v₀ i • (bilinForm n u_m (EuclideanSpace.single i (1 : ℝ)) • u_p)
          = (∑ i : CoordIdx n, v₀ i * bilinForm n u_m (EuclideanSpace.single i (1 : ℝ))) •
              u_p := by
            rw [Finset.sum_smul]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul]
      _ = bilinForm n u_m (∑ i : CoordIdx n, v₀ i • EuclideanSpace.single i (1 : ℝ)) • u_p := by
            congr 1; rw [map_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
      _ = bilinForm n u_m v₀ • u_p := by rw [sum_single_eq]
  simpa only [h_lhs, h_rhs] using hsum

namespace OppositeFrame

variable {n : ℕ} (F : OppositeFrame n)

private noncomputable def centralDilationLinearMap (t : ℝ) :
    AmbientSpace n →ₗ[ℝ] AmbientSpace n where
  toFun u :=
    (t * bilinForm n F.f u) • F.e + (t⁻¹ * bilinForm n F.e u) • F.f + (F.projLorentz u).1
  map_add' u₁ u₂ := by simp only [map_add, Submodule.coe_add, mul_add, add_smul]; abel
  map_smul' c u := by
    simp only [map_smul, Submodule.coe_smul, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
    congr 2 <;> congr 1 <;> ring

private theorem centralDilationLinearMap_one : F.centralDilationLinearMap 1 = LinearMap.id := by
  refine LinearMap.ext fun u ↦ ?_
  change (1 * bilinForm n F.f u) • F.e + (1⁻¹ * bilinForm n F.e u) • F.f + (F.projLorentz u).1 = u
  rw [inv_one, one_mul, one_mul]
  exact (F.decomp_eq u).symm

private theorem centralDilationLinearMap_comp (t₁ t₂ : ℝ) :
    (F.centralDilationLinearMap t₁).comp (F.centralDilationLinearMap t₂) =
      F.centralDilationLinearMap (t₁ * t₂) := by
  refine LinearMap.ext fun u ↦ ?_
  have he : bilinForm n F.e (F.centralDilationLinearMap t₂ u) = t₂⁻¹ * bilinForm n F.e u := by
    change bilinForm n F.e ((t₂ * bilinForm n F.f u) • F.e +
      (t₂⁻¹ * bilinForm n F.e u) • F.f + (F.projLorentz u).1) = _
    simp [F.bilinForm_e_f]
  have hf : bilinForm n F.f (F.centralDilationLinearMap t₂ u) = t₂ * bilinForm n F.f u := by
    change bilinForm n F.f ((t₂ * bilinForm n F.f u) • F.e +
      (t₂⁻¹ * bilinForm n F.e u) • F.f + (F.projLorentz u).1) = _
    simp
  have hp : F.projLorentz (F.centralDilationLinearMap t₂ u) = F.projLorentz u := by
    change F.projLorentz ((t₂ * bilinForm n F.f u) • F.e +
      (t₂⁻¹ * bilinForm n F.e u) • F.f + (F.projLorentz u).1) = _
    simp
  change (t₁ * bilinForm n F.f (F.centralDilationLinearMap t₂ u)) • F.e +
    (t₁⁻¹ * bilinForm n F.e (F.centralDilationLinearMap t₂ u)) • F.f +
    (F.projLorentz (F.centralDilationLinearMap t₂ u)).1 =
    ((t₁ * t₂) * bilinForm n F.f u) • F.e + ((t₁ * t₂)⁻¹ * bilinForm n F.e u) • F.f +
    (F.projLorentz u).1
  rw [he, hf, hp, mul_inv]
  congr 2 <;> congr 1 <;> ring

/-- The central Levi dilation $a_t \in O(V, q)$ ($t > 0$) acting by $e \mapsto t e$,
$f \mapsto t^{-1} f$, and the identity on $V'$. -/
noncomputable def centralDilation (t : ℝ) (ht : 0 < t) : OrthogonalGroup n :=
  ⟨LinearEquiv.ofLinearMap
      (F.centralDilationLinearMap t)
      (F.centralDilationLinearMap t⁻¹)
      (by
        rw [F.centralDilationLinearMap_comp, mul_inv_cancel₀ (ne_of_gt ht),
          F.centralDilationLinearMap_one])
      (by
        rw [F.centralDilationLinearMap_comp, inv_mul_cancel₀ (ne_of_gt ht),
          F.centralDilationLinearMap_one]), by
    rw [mem_orthogonalGroup_iff, isOrthogonal_iff]
    intro u
    change quadForm n ((t * bilinForm n F.f u) • F.e +
      (t⁻¹ * bilinForm n F.e u) • F.f + (F.projLorentz u).1) = quadForm n u
    rw [F.quadForm_decomp]
    have ht0 : t ≠ 0 := ne_of_gt ht
    have hmul : 2 * (t * bilinForm n F.f u) * (t⁻¹ * bilinForm n F.e u) =
        2 * bilinForm n F.f u * bilinForm n F.e u := by field_simp
    rw [hmul, ← F.quadForm_decomp, ← F.decomp_eq u]⟩

theorem centralDilation_apply (t : ℝ) (ht : 0 < t) (u : AmbientSpace n) :
    (F.centralDilation t ht).1 u =
      (t * bilinForm n F.f u) • F.e + (t⁻¹ * bilinForm n F.e u) • F.f +
        (F.projLorentz u).1 := by rfl

@[simp]
theorem centralDilation_apply_e (t : ℝ) (ht : 0 < t) :
    (F.centralDilation t ht).1 F.e = t • F.e := by simp [centralDilation_apply]

@[simp]
theorem centralDilation_apply_f (t : ℝ) (ht : 0 < t) :
    (F.centralDilation t ht).1 F.f = t⁻¹ • F.f := by
  simp [centralDilation_apply, F.bilinForm_e_f]

@[simp]
theorem centralDilation_apply_coe (t : ℝ) (ht : 0 < t) (w : F.lorentzSubspace) :
    (F.centralDilation t ht).1 w.1 = w.1 := by
  simp [centralDilation_apply, F.bilinForm_e_of_mem w.2, F.bilinForm_f_of_mem w.2]

@[simp]
theorem centralDilation_one : F.centralDilation 1 one_pos = 1 :=
  Subtype.ext (LinearEquiv.ext fun u ↦ LinearMap.congr_fun F.centralDilationLinearMap_one u)

@[simp]
theorem centralDilation_inv (t : ℝ) (ht : 0 < t) :
    (F.centralDilation t ht)⁻¹ = F.centralDilation t⁻¹ (inv_pos.mpr ht) :=
  Subtype.ext (LinearEquiv.ext fun _ ↦ rfl)

theorem centralDilation_mul (t₁ t₂ : ℝ) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    F.centralDilation t₁ ht₁ * F.centralDilation t₂ ht₂ =
      F.centralDilation (t₁ * t₂) (mul_pos ht₁ ht₂) :=
  Subtype.ext (LinearEquiv.ext fun u ↦ LinearMap.congr_fun
    (F.centralDilationLinearMap_comp t₁ t₂) u)

theorem centralDilation_zpow (t : ℝ) (ht : 0 < t) (m : ℤ) :
    (F.centralDilation t ht) ^ m = F.centralDilation (t ^ m) (zpow_pos ht m) := by
  have hnat : ∀ k : ℕ, (F.centralDilation t ht) ^ k =
      F.centralDilation (t ^ k) (pow_pos ht k) := fun k ↦ by
    induction k with
    | zero => simpa only [pow_zero] using F.centralDilation_one.symm
    | succ k ih => rw [pow_succ, ih, F.centralDilation_mul]; simp only [pow_succ]
  cases m with
  | ofNat k => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hnat k
  | negSucc k => rw [zpow_negSucc, hnat (k + 1), F.centralDilation_inv]; simp only [zpow_negSucc]

theorem centralDilation_mem_leviSubgroup (t : ℝ) (ht : 0 < t) :
    F.centralDilation t ht ∈ LeviSubgroup F.L F.Lhat := by
  rw [mem_leviSubgroup_iff]
  refine ⟨?_, ?_⟩
  · rw [orthogonalGroup_smul_def]; ext1
    rw [F.L_def, coe_orthogonalActionF1_mk, F1.coe_mk, Projectivization.mk_eq_mk_iff']
    exact ⟨Units.mk0 t (ne_of_gt ht), (F.centralDilation_apply_e t ht).symm⟩
  · rw [orthogonalGroup_smul_def]; ext1
    rw [F.Lhat_def, coe_orthogonalActionF1_mk, F1.coe_mk, Projectivization.mk_eq_mk_iff']
    exact ⟨Units.mk0 t⁻¹ (inv_ne_zero (ne_of_gt ht)), (F.centralDilation_apply_f t ht).symm⟩

private theorem orthogonalGroup_eq_of_efw {g₁ g₂ : OrthogonalGroup n}
    (he : g₁.1 F.e = g₂.1 F.e) (hf : g₁.1 F.f = g₂.1 F.f)
    (hw : ∀ w : F.lorentzSubspace, g₁.1 w.1 = g₂.1 w.1) : g₁ = g₂ := by
  refine Subtype.ext (LinearEquiv.ext fun u ↦ ?_)
  have hu := F.decomp_eq u
  conv_lhs => rw [hu]
  conv_rhs => rw [hu]
  simp only [map_add, map_smul, he, hf, hw (F.projLorentz u)]

theorem centralDilation_conj_shearOrth (t : ℝ) (ht : 0 < t) (v' : F.lorentzSubspace) :
    F.centralDilation t ht * F.shearOrth v' * (F.centralDilation t ht)⁻¹ =
      F.shearOrth (t • v') := by
  have ht0 : t ≠ 0 := ne_of_gt ht
  have h_apply : ∀ u : AmbientSpace n,
      (F.centralDilation t ht * F.shearOrth v' * (F.centralDilation t ht)⁻¹).1 u =
        (F.centralDilation t ht).1
          (F.shearLinearMap v' ((F.centralDilation t⁻¹ (inv_pos.mpr ht)).1 u)) := fun u ↦ by
    rw [F.centralDilation_inv]
    change (F.centralDilation t ht).1
      ((F.shearOrth v').1 ((F.centralDilation t⁻¹ (inv_pos.mpr ht)).1 u)) = _
    rw [F.shearOrth_apply]
  refine F.orthogonalGroup_eq_of_efw ?_ ?_ fun w ↦ ?_
  · rw [h_apply, F.centralDilation_apply_e, map_smul, F.shearLinearMap_apply_e, map_smul,
      F.centralDilation_apply_e, smul_smul, inv_mul_cancel₀ ht0, one_smul, F.shearOrth_apply_e]
  · rw [h_apply, F.centralDilation_apply_f, inv_inv, map_smul, F.shearLinearMap_apply_f,
      map_smul, map_add, map_add, map_smul, F.centralDilation_apply_e, F.centralDilation_apply_f,
      F.centralDilation_apply_coe, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
      mul_inv_cancel₀ ht0, one_smul, F.shearOrth_apply, F.shearLinearMap_apply_f,
      Submodule.coe_smul, quadForm_smul]
    congr 2; congr 1; ring
  · rw [h_apply, F.centralDilation_apply_coe, F.shearLinearMap_apply_mem v' w.2,
      map_sub, map_smul, F.centralDilation_apply_coe, F.centralDilation_apply_e,
      F.shearOrth_apply, F.shearLinearMap_apply_mem (t • v') w.2, Submodule.coe_smul,
      LinearMap.map_smul₂, smul_eq_mul, smul_smul]
    congr 2; ring

theorem centralDilation_conj_liftLorentzOrthogonal (t : ℝ) (ht : 0 < t)
    (A : F.LorentzOrthogonalGroup) :
    F.centralDilation t ht * F.liftLorentzOrthogonal A * (F.centralDilation t ht)⁻¹ =
      F.liftLorentzOrthogonal A := by
  have ht0 : t ≠ 0 := ne_of_gt ht
  have h_apply : ∀ u : AmbientSpace n,
      (F.centralDilation t ht * F.liftLorentzOrthogonal A * (F.centralDilation t ht)⁻¹).1 u =
        (F.centralDilation t ht).1
          ((F.liftLorentzOrthogonal A).1 ((F.centralDilation t⁻¹ (inv_pos.mpr ht)).1 u)) :=
    fun u ↦ by rw [F.centralDilation_inv]; rfl
  refine F.orthogonalGroup_eq_of_efw ?_ ?_ fun w ↦ ?_
  · rw [h_apply, F.centralDilation_apply_e, map_smul, F.liftLorentzOrthogonal_apply_e,
      map_smul, F.centralDilation_apply_e, smul_smul, inv_mul_cancel₀ ht0, one_smul]
  · rw [h_apply, F.centralDilation_apply_f, inv_inv, map_smul, F.liftLorentzOrthogonal_apply_f,
      map_smul, F.centralDilation_apply_f, smul_smul, mul_inv_cancel₀ ht0, one_smul]
  · rw [h_apply, F.centralDilation_apply_coe, F.liftLorentzOrthogonal_apply_coe,
      F.centralDilation_apply_coe]

/-! ### 2. Horoball Stabilizer Semidirect Product Decomposition ($G'_L = U \rtimes O(q')$) -/

private theorem liftLorentzOrthogonal_mul (A₁ A₂ : F.LorentzOrthogonalGroup) :
    F.liftLorentzOrthogonal (A₁ * A₂) =
      F.liftLorentzOrthogonal A₁ * F.liftLorentzOrthogonal A₂ := by
  refine F.orthogonalGroup_eq_of_efw ?_ ?_ fun w ↦ ?_
  · change (F.liftLorentzOrthogonal (A₁ * A₂)).1 F.e =
      (F.liftLorentzOrthogonal A₁).1 ((F.liftLorentzOrthogonal A₂).1 F.e)
    simp only [F.liftLorentzOrthogonal_apply_e]
  · change (F.liftLorentzOrthogonal (A₁ * A₂)).1 F.f =
      (F.liftLorentzOrthogonal A₁).1 ((F.liftLorentzOrthogonal A₂).1 F.f)
    simp only [F.liftLorentzOrthogonal_apply_f]
  · change (F.liftLorentzOrthogonal (A₁ * A₂)).1 w.1 =
      (F.liftLorentzOrthogonal A₁).1 ((F.liftLorentzOrthogonal A₂).1 w.1)
    simp only [F.liftLorentzOrthogonal_apply_coe]; rfl

/-- The linear projection $\ell : G'_L \to O(V', q')$ sending $g \in G'_L$ to the induced
Lorentzian orthogonal automorphism of $V' = (\mathrm{span}(e, f))^\perp$. -/
noncomputable def horoballLinearProj : F.HoroballStabilizer →* F.LorentzOrthogonalGroup where
  toFun g :=
    ⟨LinearEquiv.ofLinearMap (F.leviEnd g.1) (F.leviEnd (g⁻¹).1)
        (by
          rw [← F.leviEnd_mul_of_fix_e ((F.mem_horoballStabilizer_iff _).mp g.2)
            ((F.mem_horoballStabilizer_iff _).mp g⁻¹.2)]
          change F.leviEnd (g * g⁻¹).1 = LinearMap.id
          rw [mul_inv_cancel]; exact F.leviEnd_one)
        (by
          rw [← F.leviEnd_mul_of_fix_e ((F.mem_horoballStabilizer_iff _).mp g⁻¹.2)
            ((F.mem_horoballStabilizer_iff _).mp g.2)]
          change F.leviEnd (g⁻¹ * g).1 = LinearMap.id
          rw [inv_mul_cancel]; exact F.leviEnd_one), by
      rw [F.mem_lorentzOrthogonalGroup_iff, F.isLorentzOrthogonal_iff]
      intro w
      rw [F.lorentzQuadForm_apply, F.lorentzQuadForm_apply]
      change quadForm n (F.leviEnd g.1 w).1 = quadForm n w.1
      have hgw := F.map_coe_eq_of_fix_e ((F.mem_horoballStabilizer_iff _).mp g.2) w
      have hq : quadForm n (g.1.1 w.1) = quadForm n w.1 :=
        (isOrthogonal_iff g.1.1).mp ((mem_orthogonalGroup_iff g.1.1).mp g.1.2) w.1
      have hqd := F.quadForm_decomp (bilinForm n F.f (g.1.1 w.1)) 0 (F.leviEnd g.1 w)
      rw [zero_smul, add_zero, mul_zero, zero_add, ← hgw, hq] at hqd
      exact hqd.symm⟩
  map_one' := Subtype.ext (LinearEquiv.ext fun w ↦ by
    change F.leviEnd 1 w = w; rw [F.leviEnd_one, LinearMap.id_apply])
  map_mul' g₁ g₂ := Subtype.ext (LinearEquiv.ext fun w ↦ by
    change F.leviEnd (g₁.1 * g₂.1) w = F.leviEnd g₁.1 (F.leviEnd g₂.1 w)
    rw [F.leviEnd_mul_of_fix_e ((F.mem_horoballStabilizer_iff _).mp g₁.2)
      ((F.mem_horoballStabilizer_iff _).mp g₂.2), LinearMap.comp_apply])

@[simp]
theorem horoballLinearProj_apply (g : F.HoroballStabilizer) (w : F.lorentzSubspace) :
    (F.horoballLinearProj g).1 w = F.leviEnd g.1 w := by rfl

/-- The translation part $v'(g) = \pi_{V'}(g f) \in V'$ of an element $g \in G'_L$. -/
noncomputable def horoballTranslPart (g : F.HoroballStabilizer) : F.lorentzSubspace :=
  F.projLorentz (g.1.1 F.f)

theorem horoballTranslPart_apply (g : F.HoroballStabilizer) :
    F.horoballTranslPart g = F.projLorentz (g.1.1 F.f) := by rfl

/-- Semidirect product factorization $G'_L = U \rtimes O(q')$: every $g \in G'_L$ factors uniquely
as $g = s_{v'(g)} \cdot \ell(g)$. -/
theorem horoballStabilizer_decomp (g : F.HoroballStabilizer) :
    g.1 = F.shearOrth (F.horoballTranslPart g) *
      F.liftLorentzOrthogonal (F.horoballLinearProj g) := by
  let A := F.horoballLinearProj g
  let h : OrthogonalGroup n := g.1 * (F.liftLorentzOrthogonal A)⁻¹
  have hA_inv : (F.liftLorentzOrthogonal A)⁻¹ = F.liftLorentzOrthogonal A⁻¹ :=
    F.liftLorentzOrthogonal_inv A
  have hA_inv_mem : (F.liftLorentzOrthogonal A)⁻¹ ∈ F.HoroballStabilizer :=
    F.HoroballStabilizer.inv_mem (F.liftLorentzOrthogonal_mem_horoballStabilizer A)
  have hh_e : h.1 F.e = F.e :=
    (F.mem_horoballStabilizer_iff h).mp (F.HoroballStabilizer.mul_mem g.2 hA_inv_mem)
  have hh_levi : F.leviEnd h = LinearMap.id := by
    rw [F.leviEnd_mul_of_fix_e ((F.mem_horoballStabilizer_iff _).mp g.2)
      ((F.mem_horoballStabilizer_iff _).mp hA_inv_mem), hA_inv, F.leviEnd_liftLorentzOrthogonal]
    refine LinearMap.ext fun w ↦ ?_
    change F.leviEnd g.1 (A.1.symm w) = w
    exact A.1.apply_symm_apply w
  obtain ⟨v', hv', _⟩ :=
    F.exists_shearOrth_eq_of_mem_unipotentRadical ((F.mem_unipotentRadical_iff h).mpr ⟨hh_e,
      hh_levi⟩)
  have hv'_eq : v' = F.horoballTranslPart g := by
    have hproj := congrArg F.projLorentz (show (F.shearOrth v').1 F.f = h.1 F.f by rw [hv'])
    rw [coe_shearOrth, F.shear_apply_f, F.projLorentz_schubertVec] at hproj
    have hhf : h.1 F.f = g.1.1 F.f := by
      change g.1.1 ((F.liftLorentzOrthogonal A)⁻¹.1 F.f) = g.1.1 F.f
      rw [hA_inv, F.liftLorentzOrthogonal_apply_f]
    rw [hhf] at hproj; exact hproj
  rw [← hv'_eq, hv']
  exact (inv_mul_cancel_right g.1 (F.liftLorentzOrthogonal A)).symm

/-- Affine cocycle identity for the translation part of $G'_L = U \rtimes O(q')$. -/
theorem horoballTranslPart_mul (g₁ g₂ : F.HoroballStabilizer) :
    F.horoballTranslPart (g₁ * g₂) =
      F.horoballTranslPart g₁ + (F.horoballLinearProj g₁).1 (F.horoballTranslPart g₂) := by
  have hmul : (g₁ * g₂).1 =
      F.shearOrth (F.horoballTranslPart g₁ +
        (F.horoballLinearProj g₁).1 (F.horoballTranslPart g₂)) *
      F.liftLorentzOrthogonal (F.horoballLinearProj g₁ * F.horoballLinearProj g₂) := by
    change g₁.1 * g₂.1 = _
    rw [F.horoballStabilizer_decomp g₁, F.horoballStabilizer_decomp g₂,
      F.shearOrth_add, F.prop_P1_shear_conj, F.liftLorentzOrthogonal_mul]
    group
  rw [horoballTranslPart_apply, hmul]
  change F.projLorentz ((F.shearOrth _).1 ((F.liftLorentzOrthogonal _).1 F.f)) = _
  rw [F.liftLorentzOrthogonal_apply_f, coe_shearOrth, F.shear_apply_f, F.projLorentz_schubertVec]

/-- Affine equivariance of the Schubert cell map $h : V' \to L^{\mathrm{opp}}$ under $G'_L$. -/
theorem horoballStabilizer_smul_schubertMap (g : F.HoroballStabilizer) (w : F.lorentzSubspace) :
    g.1 • F.schubertMap w =
      F.schubertMap ((F.horoballLinearProj g).1 w + F.horoballTranslPart g) := by
  rw [F.horoballStabilizer_decomp g, mul_smul, ← F.prop_P1_schubertMap_equivariant,
    ← F.schubertMap_add, add_comm]

/-- Central dilation conjugation scales the translation part of $g \in G'_L$ by $t$ while fixing
the linear part $\ell(g)$. -/
theorem centralDilation_conj_horoball (t : ℝ) (ht : 0 < t) (g : F.HoroballStabilizer) :
    F.centralDilation t ht * g.1 * (F.centralDilation t ht)⁻¹ =
      F.shearOrth (t • F.horoballTranslPart g) *
        F.liftLorentzOrthogonal (F.horoballLinearProj g) := by
  calc
    F.centralDilation t ht * g.1 * (F.centralDilation t ht)⁻¹
        = (F.centralDilation t ht * F.shearOrth (F.horoballTranslPart g) *
            (F.centralDilation t ht)⁻¹) *
          (F.centralDilation t ht * F.liftLorentzOrthogonal (F.horoballLinearProj g) *
            (F.centralDilation t ht)⁻¹) := by
          rw [F.horoballStabilizer_decomp g]; group
    _ = F.shearOrth (t • F.horoballTranslPart g) *
          F.liftLorentzOrthogonal (F.horoballLinearProj g) := by
          rw [F.centralDilation_conj_shearOrth, F.centralDilation_conj_liftLorentzOrthogonal]

end OppositeFrame

/-! ### 3. $\tau_{\mathrm{mod}}$-Convergence, Regularity, and Limit Set -/

/-- A sequence $(g_k)$ in $O(V, q)$ $\tau_{\mathrm{mod}}$-converges to
$(L_+, L_-) \in \mathrm{F}_1^2$ if there exist nonzero null representatives $u_+ \in L_+$,
$u_- \in L_-$ and positive scalars $c_k \to 0$ with
$c_k g_k(v) \to \langle u_-, v \rangle u_+$ for all $v \in V$. -/
def TauModConvergesTo {n : ℕ} (g : ℕ → OrthogonalGroup n) (L_plus L_minus : F1 n) : Prop :=
  ∃ (u_plus u_minus : AmbientSpace n) (hu_plus : u_plus ≠ 0) (hu_minus : u_minus ≠ 0)
    (hq_plus : quadForm n u_plus = 0) (hq_minus : quadForm n u_minus = 0)
    (c : ℕ → ℝ),
    F1.mk u_plus hu_plus hq_plus = L_plus ∧
    F1.mk u_minus hu_minus hq_minus = L_minus ∧
    (∀ k, 0 < c k) ∧ Tendsto c atTop (𝓝 0) ∧
    ∀ v : AmbientSpace n,
      Tendsto (fun k ↦ c k • (g k).1 v) atTop (𝓝 (bilinForm n u_minus v • u_plus))

theorem tauModConvergesTo_comp {n : ℕ} {g : ℕ → OrthogonalGroup n} {L_plus L_minus : F1 n}
    (h : TauModConvergesTo g L_plus L_minus) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    TauModConvergesTo (fun k ↦ g (φ k)) L_plus L_minus := by
  rcases h with ⟨u_p, u_m, hup, hum, hqp, hqm, c, hLp, hLm, hc_pos, hc_zero, hlim⟩
  exact ⟨u_p, u_m, hup, hum, hqp, hqm, fun k ↦ c (φ k), hLp, hLm, fun k ↦ hc_pos (φ k),
    hc_zero.comp hφ.tendsto_atTop, fun v ↦ (hlim v).comp hφ.tendsto_atTop⟩

theorem tauModConvergesTo_inv {n : ℕ} {g : ℕ → OrthogonalGroup n} {L_plus L_minus : F1 n}
    (h : TauModConvergesTo g L_plus L_minus) :
    TauModConvergesTo (fun k ↦ (g k)⁻¹) L_minus L_plus := by
  rcases h with ⟨u_p, u_m, hup, hum, hqp, hqm, c, hLp, hLm, hc_pos, hc_zero, hlim⟩
  refine ⟨u_m, u_p, hum, hup, hqm, hqp, c, hLm, hLp, hc_pos, hc_zero, fun v ↦ ?_⟩
  refine tendsto_of_tendsto_bilinForm fun w ↦ ?_
  have h1 : Tendsto (fun k ↦ bilinForm n (c k • (g k).1 w) v) atTop
      (𝓝 (bilinForm n (bilinForm n u_m w • u_p) v)) :=
    ((continuous_bilinForm n).comp
      (continuous_id.prodMk (continuous_const (y := v)))).continuousAt.tendsto.comp (hlim w)
  have h_eq : (fun k ↦ bilinForm n w (c k • (g k)⁻¹.1 v)) =
      fun k ↦ bilinForm n (c k • (g k).1 w) v := funext fun k ↦ by
    have hgk : IsOrthogonal (g k).1 := (mem_orthogonalGroup_iff (g k).1).mp (g k).2
    rw [LinearMap.map_smul, LinearMap.map_smul₂, smul_eq_mul, smul_eq_mul]
    congr 1
    calc
      bilinForm n w ((g k)⁻¹.1 v)
          = bilinForm n ((g k).1 w) ((g k).1 ((g k)⁻¹.1 v)) := (hgk.bilinForm_map _ _).symm
      _ = bilinForm n ((g k).1 w) v := by congr 1; exact (g k).1.apply_symm_apply v
  have h_lim_eq : bilinForm n (bilinForm n u_m w • u_p) v =
      bilinForm n w (bilinForm n u_p v • u_m) := by
    rw [LinearMap.map_smul₂, LinearMap.map_smul, smul_eq_mul, smul_eq_mul, bilinForm_comm n w u_m]
    ring
  rw [h_eq, ← h_lim_eq]
  exact h1

private theorem F1_mk_map {n : ℕ} (h : OrthogonalGroup n) (u : AmbientSpace n)
    (hu : u ≠ 0) (hq : quadForm n u = 0) :
    F1.mk (h.1 u) (h.1.map_ne_zero_iff.mpr hu)
      (by rw [(isOrthogonal_iff h.1).mp ((mem_orthogonalGroup_iff h.1).mp h.2) u, hq]) =
      h • F1.mk u hu hq := by
  ext1; rw [F1.coe_mk, orthogonalGroup_smul_def, coe_orthogonalActionF1_mk]

theorem tauModConvergesTo_left_mul {n : ℕ} {g : ℕ → OrthogonalGroup n} {L_plus L_minus : F1 n}
    (hg : TauModConvergesTo g L_plus L_minus) (h : OrthogonalGroup n) :
    TauModConvergesTo (fun k ↦ h * g k) (h • L_plus) L_minus := by
  rcases hg with ⟨u_p, u_m, hup, hum, hqp, hqm, c, hLp, hLm, hc_pos, hc_zero, hlim⟩
  have hup' : h.1 u_p ≠ 0 := h.1.map_ne_zero_iff.mpr hup
  have hqp' : quadForm n (h.1 u_p) = 0 := by
    rw [(isOrthogonal_iff h.1).mp ((mem_orthogonalGroup_iff h.1).mp h.2) u_p, hqp]
  refine ⟨h.1 u_p, u_m, hup', hum, hqp', hqm, c,
    by rw [F1_mk_map h u_p hup hqp, hLp], hLm, hc_pos, hc_zero, fun v ↦ ?_⟩
  have ht := (h.1.toLinearMap.continuous_of_finiteDimensional.tendsto _).comp (hlim v)
  have h_eq : (fun k ↦ c k • (h * g k).1 v) = fun k ↦ h.1.toLinearMap (c k • (g k).1 v) :=
    funext fun k ↦ by
      change c k • h.1 ((g k).1 v) = h.1 (c k • (g k).1 v)
      exact (map_smul h.1 (c k) ((g k).1 v)).symm
  rw [h_eq]
  simpa only [Function.comp_def, LinearEquiv.coe_toLinearMap, map_smul] using ht

theorem tauModConvergesTo_conj {n : ℕ} {g : ℕ → OrthogonalGroup n} {L_plus L_minus : F1 n}
    (hg : TauModConvergesTo g L_plus L_minus) (h : OrthogonalGroup n) :
    TauModConvergesTo (fun k ↦ h * g k * h⁻¹) (h • L_plus) (h • L_minus) := by
  rcases hg with ⟨u_p, u_m, hup, hum, hqp, hqm, c, hLp, hLm, hc_pos, hc_zero, hlim⟩
  have hh : IsOrthogonal h.1 := (mem_orthogonalGroup_iff h.1).mp h.2
  have hup' : h.1 u_p ≠ 0 := h.1.map_ne_zero_iff.mpr hup
  have hum' : h.1 u_m ≠ 0 := h.1.map_ne_zero_iff.mpr hum
  have hqp' : quadForm n (h.1 u_p) = 0 := by rw [(isOrthogonal_iff h.1).mp hh u_p, hqp]
  have hqm' : quadForm n (h.1 u_m) = 0 := by rw [(isOrthogonal_iff h.1).mp hh u_m, hqm]
  refine ⟨h.1 u_p, h.1 u_m, hup', hum', hqp', hqm', c,
    by rw [F1_mk_map h u_p hup hqp, hLp], by rw [F1_mk_map h u_m hum hqm, hLm],
    hc_pos, hc_zero, fun v ↦ ?_⟩
  have ht := (h.1.toLinearMap.continuous_of_finiteDimensional.tendsto _).comp (hlim (h⁻¹.1 v))
  have hbilin : bilinForm n u_m (h⁻¹.1 v) = bilinForm n (h.1 u_m) v := by
    calc
      bilinForm n u_m (h⁻¹.1 v)
          = bilinForm n (h.1 u_m) (h.1 (h⁻¹.1 v)) := (hh.bilinForm_map _ _).symm
      _ = bilinForm n (h.1 u_m) v := by congr 1; exact h.1.apply_symm_apply v
  have h_eq : (fun k ↦ c k • (h * g k * h⁻¹).1 v) =
      fun k ↦ h.1.toLinearMap (c k • (g k).1 (h⁻¹.1 v)) :=
    funext fun k ↦ by
      change c k • h.1 ((g k).1 (h⁻¹.1 v)) = h.1 (c k • (g k).1 (h⁻¹.1 v))
      exact (map_smul h.1 (c k) ((g k).1 (h⁻¹.1 v))).symm
  rw [h_eq, ← hbilin]
  simpa only [Function.comp_def, LinearEquiv.coe_toLinearMap, map_smul] using ht

/-- Dynamical contraction property of $\tau_{\mathrm{mod}}$-convergence: if $(g_k)$
$\tau_{\mathrm{mod}}$-converges to $(L_+, L_-)$ and $M_k \to M_0 \in L_-^{\mathrm{opp}}$, then
$g_k(M_k) \to L_+$. -/
theorem tauModConvergesTo_smul_tendsto {n : ℕ} {g : ℕ → OrthogonalGroup n}
    {L_plus L_minus : F1 n} (hg : TauModConvergesTo g L_plus L_minus)
    {M : ℕ → F1 n} {M₀ : F1 n} (hM₀ : M₀ ∈ OppositeCell L_minus)
    (hM : Tendsto M atTop (𝓝 M₀)) :
    Tendsto (fun k ↦ g k • M k) atTop (𝓝 L_plus) := by
  rcases hg with ⟨u_p, u_m, hup, hum, hqp, hqm, c, hLp, hLm, hc_pos, _, hlim⟩
  obtain ⟨F, hFL⟩ := exists_oppositeFrame L_minus
  have hM₀' : M₀ ∈ OppositeCell F.L := hFL.symm ▸ hM₀
  have hev : ∀ᶠ k in atTop, M k ∈ OppositeCell F.L :=
    hM ((isOpen_oppositeCell F.L).mem_nhds hM₀')
  classical
  let w : ℕ → F.lorentzSubspace := fun k ↦
    if hk : M k ∈ OppositeCell F.L then F.schubertCellInv ⟨M k, hk⟩
    else F.schubertCellInv ⟨M₀, hM₀'⟩
  let w₀ : F.lorentzSubspace := F.schubertCellInv ⟨M₀, hM₀'⟩
  have hw_tendsto : Tendsto w atTop (𝓝 w₀) := by
    have hsub : Tendsto (fun k ↦
        (if hk : M k ∈ OppositeCell F.L then (⟨M k, hk⟩ : OppositeCell F.L) else ⟨M₀, hM₀'⟩))
        atTop (𝓝 ⟨M₀, hM₀'⟩) := by
      rw [tendsto_subtype_rng]
      refine hM.congr' ?_
      filter_upwards [hev] with k hk
      simp [hk]
    exact ((F.continuous_schubertCellInv.tendsto ⟨M₀, hM₀'⟩).comp hsub).congr fun k ↦ by
      dsimp only [Function.comp_def, w]; split_ifs <;> rfl
  let v : ℕ → AmbientSpace n := fun k ↦ F.schubertVec (w k)
  let v₀ : AmbientSpace n := F.schubertVec w₀
  have hgv_tendsto := tendsto_smul_linear_of_basis
    (fun i ↦ hlim (EuclideanSpace.single i (1 : ℝ)))
    ((F.continuous_schubertVec.tendsto w₀).comp hw_tendsto)
  have hbilin_ne : bilinForm n u_m v₀ ≠ 0 := by
    have hmk_eq : Projectivization.mk ℝ u_m hum = Projectivization.mk ℝ F.e F.e_ne_zero := by
      simpa only [F1.coe_mk] using congrArg Subtype.val
        (show F1.mk u_m hum hqm = F1.mk F.e F.e_ne_zero F.quadForm_e by rw [hLm, ← hFL, F.L_def])
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℝ u_m F.e hum F.e_ne_zero).mp hmk_eq
    rw [← ha, Units.smul_def, LinearMap.map_smul₂, smul_eq_mul, F.bilinForm_e_schubertVec, mul_one]
    exact a.ne_zero
  have hlim_ne : bilinForm n u_m v₀ • u_p ≠ 0 := smul_ne_zero hbilin_ne hup
  have hne_k : ∀ k, c k • (g k).1 (v k) ≠ 0 := fun k ↦
    smul_ne_zero (ne_of_gt (hc_pos k)) ((g k).1.map_ne_zero_iff.mpr (F.schubertVec_ne_zero (w k)))
  have hproj : Tendsto (fun k ↦ Projectivization.mk ℝ (c k • (g k).1 (v k)) (hne_k k)) atTop
      (𝓝 (Projectivization.mk ℝ (bilinForm n u_m v₀ • u_p) hlim_ne)) :=
    ((Projectivization.isOpenQuotientMap_mk' (K := ℝ)
      (V := AmbientSpace n)).continuous.tendsto _).comp (tendsto_subtype_rng.mpr hgv_tendsto)
  have h_target : Projectivization.mk ℝ (bilinForm n u_m v₀ • u_p) hlim_ne = L_plus.1 := by
    rw [← hLp, F1.coe_mk, Projectivization.mk_eq_mk_iff']
    exact ⟨Units.mk0 (bilinForm n u_m v₀) hbilin_ne, rfl⟩
  rw [tendsto_subtype_rng, ← h_target]
  refine hproj.congr' ?_
  filter_upwards [hev] with k hk
  have hMk : F.schubertMap (w k) = M k := by
    dsimp only [w]
    split_ifs
    exact (F.coe_schubertCellMap _).symm.trans
      (congrArg Subtype.val (F.schubertCellMap_schubertCellInv ⟨M k, hk⟩))
  rw [← hMk, F.schubertMap_eq_mk, orthogonalGroup_smul_def, coe_orthogonalActionF1_mk,
    Projectivization.mk_eq_mk_iff']
  exact ⟨Units.mk0 (c k) (ne_of_gt (hc_pos k)), rfl⟩

/-- Uniqueness of the attracting isotropic line in $\tau_{\mathrm{mod}}$-convergence: if $(g_k)$
$\tau_{\mathrm{mod}}$-converges to both $(L_1, M_1)$ and $(L_2, M_2)$, then $L_1 = L_2$. -/
theorem tauModConvergesTo_unique_left {n : ℕ} {g : ℕ → OrthogonalGroup n}
    {L₁ M₁ L₂ M₂ : F1 n}
    (h₁ : TauModConvergesTo g L₁ M₁) (h₂ : TauModConvergesTo g L₂ M₂) :
    L₁ = L₂ := by
  obtain ⟨F, hFL⟩ := exists_oppositeFrame M₁
  have hM : ∃ M₀ : F1 n, M₀ ∈ OppositeCell M₁ ∧ M₀ ∈ OppositeCell M₂ := by
    obtain ⟨v', hv'⟩ : ∃ v' : F.lorentzSubspace, F.schubertMap v' ∈ OppositeCell M₂ := by
      by_contra hnot
      push Not at hnot
      have hsub : OppositeCell F.L ⊆ QuadricAtInfinity M₂ := by
        intro M hM
        have hM_eq : F.schubertMap (F.schubertCellInv ⟨M, hM⟩) = M :=
          (F.coe_schubertCellMap _).symm.trans
            (congrArg Subtype.val (F.schubertCellMap_schubertCellInv ⟨M, hM⟩))
        have hmem := hnot (F.schubertCellInv ⟨M, hM⟩)
        rw [hM_eq, mem_oppositeCell_iff, areOpposite_iff_not_spanIsotropic, not_not] at hmem
        exact (mem_quadricAtInfinity_iff M₂ M).mpr hmem
      have hall : ∀ v' : F.lorentzSubspace, bilinForm n M₂.1.rep (F.schubertVec v') = 0 := by
        intro v'
        have hv'Q : F.schubertMap v' ∈ QuadricAtInfinity M₂ :=
          hsub (F.schubertMap_mem_oppositeCell v')
        rw [F.schubertMap_eq_mk, mem_quadricAtInfinity_iff,
          spanIsotropic_iff_bilinForm_rep_eq_zero] at hv'Q
        obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℝ (F.schubertVec v')
          (F.schubertVec_ne_zero v')
        rw [F1.coe_mk, ← ha, Units.smul_def, LinearMap.map_smul, smul_eq_mul] at hv'Q
        exact (mul_eq_zero.mp hv'Q).resolve_left a.ne_zero
      have hf0 : bilinForm n M₂.1.rep F.f = 0 := by
        have h0 := hall 0
        rw [F.schubertVec_def, Submodule.coe_zero, map_zero, mul_zero, zero_smul, zero_add,
          add_zero] at h0
        exact h0
      have hw0 : ∀ w : F.lorentzSubspace, bilinForm n M₂.1.rep w.1 = 0 := by
        intro w
        have h1 := hall w
        have h2 := hall (-w)
        rw [F.schubertVec_def] at h1 h2
        simp only [Submodule.coe_neg, quadForm_neg, map_add, map_neg, map_smul, smul_eq_mul,
          hf0, add_zero] at h1 h2
        linarith
      have he0 : bilinForm n M₂.1.rep F.e = 0 := by
        have h1 := hall F.spacelikeVec
        rw [F.schubertVec_def, F.quadForm_spacelikeVec, map_add, map_add, map_smul, smul_eq_mul,
          hf0, hw0 F.spacelikeVec, add_zero, add_zero] at h1
        linarith
      have hallV : ∀ u : AmbientSpace n, bilinForm n M₂.1.rep u = 0 := by
        intro u
        rw [F.decomp_eq u, map_add, map_add, map_smul, map_smul, he0, hf0, hw0 (F.projLorentz u)]
        simp
      have h0 : M₂.1.rep = 0 := by
        ext k
        rw [← bilinForm_coordDualVec, bilinForm_comm, hallV (coordDualVec n k)]
        rfl
      exact M₂.1.rep_ne_zero h0
    exact ⟨F.schubertMap v', hFL ▸ F.schubertMap_mem_oppositeCell v', hv'⟩
  rcases hM with ⟨M₀, hM₁, hM₂⟩
  exact tendsto_nhds_unique
    (tauModConvergesTo_smul_tendsto h₁ hM₁ tendsto_const_nhds)
    (tauModConvergesTo_smul_tendsto h₂ hM₂ tendsto_const_nhds)

/-- A subgroup $\Gamma \le O(V, q)$ is $\tau_{\mathrm{mod}}$-regular if every injective sequence
in $\Gamma$ admits a $\tau_{\mathrm{mod}}$-convergent subsequence. -/
def IsTauModRegular {n : ℕ} (Γ : Subgroup (OrthogonalGroup n)) : Prop :=
  ∀ γ : ℕ → Γ, Function.Injective γ →
    ∃ (φ : ℕ → ℕ) (L_plus L_minus : F1 n),
      StrictMono φ ∧ TauModConvergesTo (fun k ↦ (γ (φ k) : OrthogonalGroup n)) L_plus L_minus

theorem tauModConvergesTo_iff {n : ℕ} (g : ℕ → OrthogonalGroup n) (L_plus L_minus : F1 n) :
    TauModConvergesTo g L_plus L_minus ↔
      ∃ (u_plus u_minus : AmbientSpace n) (hu_plus : u_plus ≠ 0) (hu_minus : u_minus ≠ 0)
        (hq_plus : quadForm n u_plus = 0) (hq_minus : quadForm n u_minus = 0)
        (c : ℕ → ℝ),
        F1.mk u_plus hu_plus hq_plus = L_plus ∧
        F1.mk u_minus hu_minus hq_minus = L_minus ∧
        (∀ k, 0 < c k) ∧ Tendsto c atTop (𝓝 0) ∧
        ∀ v : AmbientSpace n,
          Tendsto (fun k ↦ c k • (g k).1 v) atTop (𝓝 (bilinForm n u_minus v • u_plus)) := by
  rfl

theorem isTauModRegular_iff {n : ℕ} (Γ : Subgroup (OrthogonalGroup n)) :
    IsTauModRegular Γ ↔
      ∀ γ : ℕ → Γ, Function.Injective γ →
        ∃ (φ : ℕ → ℕ) (L_plus L_minus : F1 n),
          StrictMono φ ∧
            TauModConvergesTo (fun k ↦ (γ (φ k) : OrthogonalGroup n)) L_plus L_minus := by rfl

/-- The $\tau_{\mathrm{mod}}$-limit set
$\Lambda_{\tau_{\mathrm{mod}}}(\Gamma) \subseteq \mathrm{F}_1$ of attracting isotropic lines
of $\tau_{\mathrm{mod}}$-convergent injective sequences in $\Gamma$. -/
def tauModLimitSet {n : ℕ} (Γ : Subgroup (OrthogonalGroup n)) : Set (F1 n) :=
  { L_plus : F1 n | ∃ (γ : ℕ → Γ) (L_minus : F1 n),
      Function.Injective γ ∧
      TauModConvergesTo (fun k ↦ (γ k : OrthogonalGroup n)) L_plus L_minus }

theorem mem_tauModLimitSet_iff {n : ℕ} (Γ : Subgroup (OrthogonalGroup n)) (L_plus : F1 n) :
    L_plus ∈ tauModLimitSet Γ ↔
      ∃ (γ : ℕ → Γ) (L_minus : F1 n),
        Function.Injective γ ∧
        TauModConvergesTo (fun k ↦ (γ k : OrthogonalGroup n)) L_plus L_minus := by rfl

theorem tauModLimitSet_smul_mem {n : ℕ} {Γ : Subgroup (OrthogonalGroup n)} {γ₀ : OrthogonalGroup n}
    (hγ₀ : γ₀ ∈ Γ) {L' : F1 n} (hL' : L' ∈ tauModLimitSet Γ) :
    γ₀ • L' ∈ tauModLimitSet Γ := by
  rcases hL' with ⟨γ, L_minus, hinj, hconv⟩
  refine ⟨fun k ↦ ⟨γ₀, hγ₀⟩ * γ k, L_minus, fun i j hij ↦ hinj (mul_left_cancel hij), ?_⟩
  exact tauModConvergesTo_left_mul hconv γ₀

theorem tauModLimitSet_conj {n : ℕ} (Γ : Subgroup (OrthogonalGroup n)) (h : OrthogonalGroup n) :
    tauModLimitSet (Γ.map (MulAut.conj h).toMonoidHom) = (h • ·) '' tauModLimitSet Γ := by
  let e : Γ ≃* Γ.map (MulAut.conj h).toMonoidHom :=
    Γ.equivMapOfInjective (MulAut.conj h).toMonoidHom (MulAut.conj h).injective
  have he_val : ∀ x : Γ, (e x : OrthogonalGroup n) = h * (x : OrthogonalGroup n) * h⁻¹ :=
    fun _ ↦ rfl
  ext L'
  constructor
  · rintro ⟨γ, L_minus, hinj, hconv⟩
    have hδ_eq : (fun k ↦ (e.symm (γ k) : OrthogonalGroup n)) =
        fun k ↦ h⁻¹ * (γ k : OrthogonalGroup n) * (h⁻¹)⁻¹ := funext fun k ↦ by
      have hk : h * (e.symm (γ k) : OrthogonalGroup n) * h⁻¹ = (γ k : OrthogonalGroup n) := by
        rw [← he_val (e.symm (γ k)), e.apply_symm_apply]
      rw [← hk]; group
    refine ⟨h⁻¹ • L', ⟨fun k ↦ e.symm (γ k), h⁻¹ • L_minus, e.symm.injective.comp hinj, ?_⟩,
      smul_inv_smul h L'⟩
    rw [hδ_eq]; exact tauModConvergesTo_conj hconv h⁻¹
  · rintro ⟨L₀, ⟨γ, L_minus, hinj, hconv⟩, rfl⟩
    refine ⟨fun k ↦ e (γ k), h • L_minus, e.injective.comp hinj, ?_⟩
    have h_eq : (fun k ↦ (e (γ k) : OrthogonalGroup n)) =
        fun k ↦ h * (γ k : OrthogonalGroup n) * h⁻¹ := funext fun k ↦ he_val (γ k)
    rw [h_eq]; exact tauModConvergesTo_conj hconv h

theorem isTauModRegular_conj {n : ℕ} {Γ : Subgroup (OrthogonalGroup n)}
    (hreg : IsTauModRegular Γ) (h : OrthogonalGroup n) :
    IsTauModRegular (Γ.map (MulAut.conj h).toMonoidHom) := by
  let e : Γ ≃* Γ.map (MulAut.conj h).toMonoidHom :=
    Γ.equivMapOfInjective (MulAut.conj h).toMonoidHom (MulAut.conj h).injective
  intro γ hinj
  obtain ⟨φ, L_plus, L_minus, hφ, hconv⟩ := hreg (fun k ↦ e.symm (γ k)) (e.symm.injective.comp hinj)
  refine ⟨φ, h • L_plus, h • L_minus, hφ, ?_⟩
  have h_eq : (fun k ↦ h * (e.symm (γ (φ k)) : OrthogonalGroup n) * h⁻¹) =
      fun k ↦ (γ (φ k) : OrthogonalGroup n) := funext fun k ↦ by
    change (e (e.symm (γ (φ k))) : OrthogonalGroup n) = _
    rw [e.apply_symm_apply]
  rw [← h_eq]; exact tauModConvergesTo_conj hconv h

private theorem tauModConvergesTo_exists_unit {n : ℕ} {g : ℕ → OrthogonalGroup n}
    {L_plus L_minus : F1 n} (h : TauModConvergesTo g L_plus L_minus) :
    ∃ (u_plus u_minus : AmbientSpace n) (hu_plus : ‖u_plus‖ = 1) (hu_minus : ‖u_minus‖ = 1)
      (hq_plus : quadForm n u_plus = 0) (hq_minus : quadForm n u_minus = 0)
      (c : ℕ → ℝ),
      F1.mk u_plus (norm_ne_zero_iff.mp (by rw [hu_plus]; exact one_ne_zero)) hq_plus = L_plus ∧
      F1.mk u_minus (norm_ne_zero_iff.mp (by rw [hu_minus]; exact one_ne_zero)) hq_minus =
        L_minus ∧
      (∀ k, 0 < c k) ∧ Tendsto c atTop (𝓝 0) ∧
      ∀ v : AmbientSpace n,
        Tendsto (fun k ↦ c k • (g k).1 v) atTop (𝓝 (bilinForm n u_minus v • u_plus)) := by
  rcases h with ⟨u_p, u_m, hup, hum, hqp, hqm, c, hLp, hLm, hc_pos, hc_zero, hlim⟩
  have ha : 0 < ‖u_p‖ := norm_pos_iff.mpr hup
  have hb : 0 < ‖u_m‖ := norm_pos_iff.mpr hum
  refine ⟨‖u_p‖⁻¹ • u_p, ‖u_m‖⁻¹ • u_m, norm_smul_inv_norm hup, norm_smul_inv_norm hum,
    by rw [quadForm_smul, hqp, mul_zero], by rw [quadForm_smul, hqm, mul_zero],
    fun k ↦ (‖u_p‖ * ‖u_m‖)⁻¹ * c k, ?_, ?_,
    fun k ↦ mul_pos (inv_pos.mpr (mul_pos ha hb)) (hc_pos k),
    by simpa only [mul_zero] using hc_zero.const_mul (‖u_p‖ * ‖u_m‖)⁻¹, fun v ↦ ?_⟩
  · rw [← hLp]; ext1; rw [F1.coe_mk, F1.coe_mk, Projectivization.mk_eq_mk_iff']
    exact ⟨Units.mk0 ‖u_p‖⁻¹ (inv_ne_zero (ne_of_gt ha)), rfl⟩
  · rw [← hLm]; ext1; rw [F1.coe_mk, F1.coe_mk, Projectivization.mk_eq_mk_iff']
    exact ⟨Units.mk0 ‖u_m‖⁻¹ (inv_ne_zero (ne_of_gt hb)), rfl⟩
  · have ht := (hlim v).const_smul (‖u_p‖ * ‖u_m‖)⁻¹
    have h_lhs : (fun k ↦ (‖u_p‖ * ‖u_m‖)⁻¹ • (c k • (g k).1 v)) =
        fun k ↦ ((‖u_p‖ * ‖u_m‖)⁻¹ * c k) • (g k).1 v := funext fun k ↦ smul_smul _ _ _
    have h_rhs : (‖u_p‖ * ‖u_m‖)⁻¹ • (bilinForm n u_m v • u_p) =
        bilinForm n (‖u_m‖⁻¹ • u_m) v • (‖u_p‖⁻¹ • u_p) := by
      rw [LinearMap.map_smul₂, smul_eq_mul, smul_smul, smul_smul, mul_inv]; congr 1; ring
    rw [h_lhs, h_rhs] at ht; exact ht

private def buildHist {α : Type*} (f : List α → ℕ → α) : ℕ → List α
  | 0 => []
  | m + 1 => f (buildHist f m) m :: buildHist f m

private theorem mem_buildHist {α : Type*} (f : List α → ℕ → α) {j m : ℕ} (hjm : j < m) :
    f (buildHist f j) j ∈ buildHist f m := by
  induction m with
  | zero => exact absurd hjm (Nat.not_lt_zero j)
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hjm with hlt | rfl
    · exact List.mem_cons_of_mem _ (ih hlt)
    · exact List.mem_cons_self

private theorem diagonal_subseq_tauMod {n : ℕ} {Γ : Subgroup (OrthogonalGroup n)}
    (γ : ℕ → ℕ → Γ) (u_p u_m : ℕ → AmbientSpace n) (c : ℕ → ℕ → ℝ)
    {u_p0 u_m0 : AmbientSpace n}
    (hγ_inj : ∀ m, Function.Injective (γ m))
    (hc_pos : ∀ m k, 0 < c m k) (hc_zero : ∀ m, Tendsto (c m) atTop (𝓝 0))
    (hup_lim : Tendsto u_p atTop (𝓝 u_p0)) (hum_lim : Tendsto u_m atTop (𝓝 u_m0))
    (hlim : ∀ m v, Tendsto (fun k ↦ c m k • (γ m k : OrthogonalGroup n).1 v) atTop
      (𝓝 (bilinForm n (u_m m) v • u_p m))) :
    ∃ (δ : ℕ → Γ) (d : ℕ → ℝ), Function.Injective δ ∧ (∀ m, 0 < d m) ∧
      Tendsto d atTop (𝓝 0) ∧
      ∀ v : AmbientSpace n,
        Tendsto (fun m ↦ d m • (δ m : OrthogonalGroup n).1 v) atTop
          (𝓝 (bilinForm n u_m0 v • u_p0)) := by
  have hstep_ex : ∀ (S : List Γ) (m : ℕ), ∃ k : ℕ,
      γ m k ∉ S ∧ c m k < 1 / ((m : ℝ) + 1) ∧
      ∀ i : CoordIdx n,
        ‖c m k • (γ m k : OrthogonalGroup n).1 (EuclideanSpace.single i (1 : ℝ)) -
          bilinForm n (u_m m) (EuclideanSpace.single i (1 : ℝ)) • u_p m‖ <
          1 / ((m : ℝ) + 1) := by
    intro S m
    have hε : 0 < 1 / ((m : ℝ) + 1) := by positivity
    have h_avoid : ∀ᶠ k in atTop, γ m k ∉ S := by
      rcases (S.finite_toSet.preimage (hγ_inj m).injOn).bddAbove with ⟨N, hN⟩
      filter_upwards [eventually_gt_atTop N] with k hk hmem
      exact absurd (hN hmem) (not_le_of_gt hk)
    have h_basis : ∀ᶠ k in atTop, ∀ i : CoordIdx n,
        ‖c m k • (γ m k : OrthogonalGroup n).1 (EuclideanSpace.single i (1 : ℝ)) -
          bilinForm n (u_m m) (EuclideanSpace.single i (1 : ℝ)) • u_p m‖ <
          1 / ((m : ℝ) + 1) := by
      rw [eventually_all]
      intro i
      filter_upwards [(hlim m (EuclideanSpace.single i (1 : ℝ))).eventually
        (Metric.ball_mem_nhds _ hε)] with k hk
      simpa only [Metric.mem_ball, dist_eq_norm] using hk
    exact (h_avoid.and (((hc_zero m).eventually (gt_mem_nhds hε)).and h_basis)).exists
  let pick (S : List Γ) (m : ℕ) : ℕ := Classical.choose (hstep_ex S m)
  let stepFn (S : List Γ) (m : ℕ) : Γ := γ m (pick S m)
  let hist : ℕ → List Γ := buildHist stepFn
  let idx : ℕ → ℕ := fun m ↦ pick (hist m) m
  let δ : ℕ → Γ := fun m ↦ γ m (idx m)
  let d : ℕ → ℝ := fun m ↦ c m (idx m)
  have hspec : ∀ m, δ m ∉ hist m ∧ d m < 1 / ((m : ℝ) + 1) ∧
      ∀ i : CoordIdx n,
        ‖d m • (δ m : OrthogonalGroup n).1 (EuclideanSpace.single i (1 : ℝ)) -
          bilinForm n (u_m m) (EuclideanSpace.single i (1 : ℝ)) • u_p m‖ <
          1 / ((m : ℝ) + 1) :=
    fun m ↦ Classical.choose_spec (hstep_ex (hist m) m)
  have hδ_inj : Function.Injective δ := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd (hij ▸ mem_buildHist stepFn hlt) (hspec j).1
    · rfl
    · exact absurd (hij.symm ▸ mem_buildHist stepFn hgt) (hspec i).1
  have hinv_tendsto : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hd_pos : ∀ m, 0 < d m := fun m ↦ hc_pos m (idx m)
  have hd_zero : Tendsto d atTop (𝓝 0) :=
    squeeze_zero (fun m ↦ le_of_lt (hd_pos m)) (fun m ↦ le_of_lt (hspec m).2.1) hinv_tendsto
  have hbasis_lim : ∀ i : CoordIdx n,
      Tendsto (fun m ↦ d m • (δ m : OrthogonalGroup n).1 (EuclideanSpace.single i (1 : ℝ))) atTop
        (𝓝 (bilinForm n u_m0 (EuclideanSpace.single i (1 : ℝ)) • u_p0)) := by
    intro i
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    rcases (Metric.tendsto_atTop.mp hinv_tendsto) (ε / 2) hε2 with ⟨N₁, hN₁⟩
    have h2_lim : Tendsto (fun m ↦
        bilinForm n (u_m m) (EuclideanSpace.single i (1 : ℝ)) • u_p m) atTop
        (𝓝 (bilinForm n u_m0 (EuclideanSpace.single i (1 : ℝ)) • u_p0)) :=
      (((continuous_bilinForm n).comp
        (continuous_id.prodMk (continuous_const (y := EuclideanSpace.single i (1 : ℝ))))).tendsto
        u_m0 |>.comp hum_lim).smul hup_lim
    rcases (Metric.tendsto_atTop.mp h2_lim) (ε / 2) hε2 with ⟨N₂, hN₂⟩
    refine ⟨max N₁ N₂, fun m hm ↦ ?_⟩
    have hpos : 0 ≤ 1 / ((m : ℝ) + 1) := by positivity
    have hle : 1 / ((m : ℝ) + 1) < ε / 2 := by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hpos] using
        hN₁ m (le_trans (le_max_left N₁ N₂) hm)
    have hdist1 : dist (d m • (δ m : OrthogonalGroup n).1 (EuclideanSpace.single i (1 : ℝ)))
        (bilinForm n (u_m m) (EuclideanSpace.single i (1 : ℝ)) • u_p m) < ε / 2 := by
      rw [dist_eq_norm]; exact lt_trans ((hspec m).2.2 i) hle
    exact lt_of_le_of_lt (dist_triangle _ _ _)
      (by linarith [hN₂ m (le_trans (le_max_right N₁ N₂) hm)])
  exact ⟨δ, d, hδ_inj, hd_pos, hd_zero,
    fun v ↦ tendsto_smul_linear_of_basis hbasis_lim tendsto_const_nhds⟩

private structure UnitTauModData {n : ℕ} (Γ : Subgroup (OrthogonalGroup n)) (L : F1 n) where
  γ : ℕ → Γ
  u_p : AmbientSpace n
  u_m : AmbientSpace n
  hup : ‖u_p‖ = 1
  hum : ‖u_m‖ = 1
  hqp : quadForm n u_p = 0
  hqm : quadForm n u_m = 0
  c : ℕ → ℝ
  hinj : Function.Injective γ
  hLp : F1.mk u_p (norm_ne_zero_iff.mp (by rw [hup]; exact one_ne_zero)) hqp = L
  hc_pos : ∀ k, 0 < c k
  hc_zero : Tendsto c atTop (𝓝 0)
  hlim : ∀ v : AmbientSpace n,
    Tendsto (fun k ↦ c k • (γ k : OrthogonalGroup n).1 v) atTop (𝓝 (bilinForm n u_m v • u_p))

private theorem tendsto_F1_mk_eq {n : ℕ} {u : ℕ → AmbientSpace n} {u₀ : AmbientSpace n}
    (hu : ∀ m, u m ≠ 0) (hu₀ : u₀ ≠ 0) (hqu : ∀ m, quadForm n (u m) = 0)
    (hqu₀ : quadForm n u₀ = 0) (hu_lim : Tendsto u atTop (𝓝 u₀))
    {L : ℕ → F1 n} {L₀ : F1 n} (hL : ∀ m, F1.mk (u m) (hu m) (hqu m) = L m)
    (hL_lim : Tendsto L atTop (𝓝 L₀)) :
    F1.mk u₀ hu₀ hqu₀ = L₀ := by
  have hsub : Tendsto (fun m ↦ (⟨u m, hu m⟩ : { x : AmbientSpace n // x ≠ 0 }))
      atTop (𝓝 ⟨u₀, hu₀⟩) := tendsto_subtype_rng.mpr hu_lim
  have hproj : Tendsto (fun m ↦ (L m : ℙ ℝ (AmbientSpace n))) atTop
      (𝓝 (Projectivization.mk ℝ u₀ hu₀)) := by
    refine (((Projectivization.isOpenQuotientMap_mk' (K := ℝ)
      (V := AmbientSpace n)).continuous.tendsto _).comp hsub).congr fun m ↦ ?_
    rw [← hL m, F1.coe_mk, Function.comp_apply, Projectivization.mk'_eq_mk]
  ext1
  rw [F1.coe_mk]
  exact tendsto_nhds_unique hproj ((continuous_subtype_val.tendsto L₀).comp hL_lim)

/-- The $\tau_{\mathrm{mod}}$-limit set $\Lambda_{\tau_{\mathrm{mod}}}(\Gamma)$ is closed in
$\mathrm{F}_1$. -/
theorem isClosed_tauModLimitSet {n : ℕ} (Γ : Subgroup (OrthogonalGroup n)) :
    IsClosed (tauModLimitSet Γ) := by
  refine IsSeqClosed.isClosed fun L L₀ hL_mem hL_tendsto ↦ ?_
  have hnonempty : ∀ j, Nonempty (UnitTauModData Γ (L j)) := fun j ↦ by
    rcases hL_mem j with ⟨γ, _, hinj, hconv⟩
    rcases tauModConvergesTo_exists_unit hconv with
      ⟨u_p, u_m, hup, hum, hqp, hqm, c, hLp, _, hc_pos, hc_zero, hlim⟩
    exact ⟨⟨γ, u_p, u_m, hup, hum, hqp, hqm, c, hinj, hLp, hc_pos, hc_zero, hlim⟩⟩
  obtain ⟨w⟩ : Nonempty (∀ j, UnitTauModData Γ (L j)) :=
    ⟨fun j ↦ Classical.choice (hnonempty j)⟩
  obtain ⟨u_p0, hup0_s, φ₁, hφ₁_mono, hup₁_lim⟩ :=
    (isCompact_sphere (0 : AmbientSpace n) 1).tendsto_subseq
      (fun j ↦ mem_sphere_zero_iff_norm.mpr (w j).hup)
  obtain ⟨u_m0, hum0_s, φ₂, hφ₂_mono, hum_lim⟩ :=
    (isCompact_sphere (0 : AmbientSpace n) 1).tendsto_subseq
      (fun j ↦ mem_sphere_zero_iff_norm.mpr (w (φ₁ j)).hum)
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ_mono : StrictMono φ := hφ₁_mono.comp hφ₂_mono
  have hup_lim : Tendsto (fun m ↦ (w (φ m)).u_p) atTop (𝓝 u_p0) :=
    hup₁_lim.comp hφ₂_mono.tendsto_atTop
  have hup0_ne : u_p0 ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hup0_s]; exact one_ne_zero)
  have hum0_ne : u_m0 ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hum0_s]; exact one_ne_zero)
  have hqp0 : quadForm n u_p0 = 0 :=
    (isClosed_eq (continuous_quadForm n) continuous_const).mem_of_tendsto hup_lim
      (Eventually.of_forall fun m ↦ (w (φ m)).hqp)
  have hqm0 : quadForm n u_m0 = 0 :=
    (isClosed_eq (continuous_quadForm n) continuous_const).mem_of_tendsto hum_lim
      (Eventually.of_forall fun m ↦ (w (φ m)).hqm)
  have hL0_eq : F1.mk u_p0 hup0_ne hqp0 = L₀ :=
    tendsto_F1_mk_eq
      (fun m ↦ norm_ne_zero_iff.mp (by rw [(w (φ m)).hup]; exact one_ne_zero))
      hup0_ne (fun m ↦ (w (φ m)).hqp) hqp0 hup_lim
      (fun m ↦ (w (φ m)).hLp) (hL_tendsto.comp hφ_mono.tendsto_atTop)
  obtain ⟨δ, d, hδ_inj, hd_pos, hd_zero, hδ_lim⟩ :=
    diagonal_subseq_tauMod (fun m ↦ (w (φ m)).γ) (fun m ↦ (w (φ m)).u_p) (fun m ↦ (w (φ m)).u_m)
      (fun m ↦ (w (φ m)).c) (fun m ↦ (w (φ m)).hinj) (fun m ↦ (w (φ m)).hc_pos)
      (fun m ↦ (w (φ m)).hc_zero) hup_lim hum_lim (fun m ↦ (w (φ m)).hlim)
  exact ⟨δ, F1.mk u_m0 hum0_ne hqm0, hδ_inj,
    u_p0, u_m0, hup0_ne, hum0_ne, hqp0, hqm0, d, hL0_eq, rfl, hd_pos, hd_zero, hδ_lim⟩

/-- The $\tau_{\mathrm{mod}}$-limit set $\Lambda_{\tau_{\mathrm{mod}}}(\Gamma)$ is compact in
$\mathrm{F}_1$. -/
theorem isCompact_tauModLimitSet {n : ℕ} (Γ : Subgroup (OrthogonalGroup n)) :
    IsCompact (tauModLimitSet Γ) :=
  (isClosed_tauModLimitSet Γ).isCompact

/-! ### 4. Limit Set Inclusion, Parabolic Counterexample, and Proper Discontinuity -/

/-- For every subgroup $\Gamma \le G'_L$ preserving the horoball at $L$, its
$\tau_{\mathrm{mod}}$-limit set is contained in the projective conic $Q_L$. -/
theorem lemma_limitSet_subset_quadricAtInfinity {n : ℕ} (F : OppositeFrame n)
    {Γ : Subgroup (OrthogonalGroup n)} (hΓ : Γ ≤ F.HoroballStabilizer) :
    tauModLimitSet Γ ⊆ QuadricAtInfinity F.L := by
  rintro L_plus ⟨γ, _, _, hconv⟩
  rcases tauModConvergesTo_inv hconv with
    ⟨u_m, u_p, hum, _, _, _, c, _, hLp, _, hc_zero, hlim⟩
  have h1 := hlim F.e
  have hfix : ∀ k, ((γ k : OrthogonalGroup n)⁻¹).1 F.e = F.e :=
    fun k ↦ (F.mem_horoballStabilizer_iff _).mp (F.HoroballStabilizer.inv_mem (hΓ (γ k).2))
  simp only [hfix] at h1
  have h2 : Tendsto (fun k ↦ c k • F.e) atTop (𝓝 (0 : AmbientSpace n)) := by
    simpa only [zero_smul] using hc_zero.smul_const F.e
  have hbilin : bilinForm n F.e u_p = 0 := by
    rw [bilinForm_comm]
    exact (smul_eq_zero.mp (tendsto_nhds_unique h1 h2)).resolve_right hum
  rw [← hLp, F.L_def, mem_quadricAtInfinity_iff, spanIsotropic_mk_iff]
  exact hbilin

private def iterNat (step : ℕ → ℕ) (x₀ : ℕ) : ℕ → ℕ
  | 0 => x₀
  | r + 1 => step (iterNat step x₀ r)

private theorem exists_strictMono_int_of_infinite_nonneg {m : ℕ → ℤ} (hinj : Function.Injective m)
    (hinf : { k : ℕ | 0 ≤ m k }.Infinite) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (m ∘ φ) atTop atTop := by
  have hex0 : ∃ k, 0 ≤ m k := hinf.nonempty
  have hstep : ∀ j : ℕ, ∃ k, j < k ∧ 0 ≤ m k ∧ m j < m k := fun j ↦ by
    have hfin_val : { k : ℕ | 0 ≤ m k ∧ m k ≤ m j }.Finite :=
      (Set.finite_Icc (0 : ℤ) (m j)).preimage hinj.injOn
    obtain ⟨k, hk0, hknot⟩ := (hinf.sdiff ((Set.finite_le_nat j).union hfin_val)).nonempty
    simp only [mem_union, mem_ofPred_eq, not_or, not_le, not_and] at hknot
    exact ⟨k, hknot.1, hk0, hknot.2 hk0⟩
  let φ : ℕ → ℕ := iterNat (fun j ↦ Classical.choose (hstep j)) (Classical.choose hex0)
  have hφ_mono : StrictMono φ :=
    strictMono_nat_of_lt_succ fun r ↦ (Classical.choose_spec (hstep (φ r))).1
  have hm_ge : ∀ r : ℕ, m (φ 0) + (r : ℤ) ≤ m (φ r) := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih =>
      have hsucc : φ (r + 1) = Classical.choose (hstep (φ r)) := rfl
      have hlt := (Classical.choose_spec (hstep (φ r))).2.2
      rw [← hsucc] at hlt
      omega
  refine ⟨φ, hφ_mono, tendsto_atTop_atTop.mpr fun b ↦ ⟨(max 0 (b - m (φ 0))).toNat, fun r hr ↦ ?_⟩⟩
  dsimp only [Function.comp_def]
  have := hm_ge r
  omega

private theorem tauModConvergesTo_centralDilation_zpow {n : ℕ} (F : OppositeFrame n)
    {m : ℕ → ℤ} (hm : Tendsto m atTop atTop) :
    TauModConvergesTo (fun k ↦ (F.centralDilation 2 (by norm_num)) ^ (m k)) F.L F.Lhat := by
  let c : ℕ → ℝ := fun k ↦ ((2 : ℝ) ^ (m k))⁻¹
  have hc_pos : ∀ k, 0 < c k := fun k ↦ inv_pos.mpr (zpow_pos (by norm_num) (m k))
  have hc_zero : Tendsto c atTop (𝓝 0) := by
    have htoNat : Tendsto (fun k ↦ (m k).toNat) atTop atTop := by
      rw [tendsto_atTop_atTop] at hm ⊢
      intro N; rcases hm (N : ℤ) with ⟨K, hK⟩
      exact ⟨K, fun k hk ↦ by have := hK k hk; omega⟩
    refine ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).comp htoNat).congr' ?_
    filter_upwards [hm (eventually_ge_atTop 0)] with k hk
    dsimp only [Function.comp_def, c]
    have hmk : ((m k).toNat : ℤ) = m k := Int.toNat_of_nonneg hk
    conv_rhs => rw [← hmk]
    rw [zpow_natCast, one_div, inv_pow]
  refine ⟨F.e, F.f, F.e_ne_zero, F.f_ne_zero, F.quadForm_e, F.quadForm_f, c,
    F.L_def.symm, F.Lhat_def.symm, hc_pos, hc_zero, fun v ↦ ?_⟩
  have hform : (fun k ↦ c k • ((F.centralDilation 2 (by norm_num)) ^ (m k)).1 v) =
      fun k ↦ bilinForm n F.f v • F.e + ((c k) ^ 2 * bilinForm n F.e v) • F.f +
        c k • (F.projLorentz v).1 := funext fun k ↦ by
    rw [F.centralDilation_zpow 2 (by norm_num) (m k), F.centralDilation_apply,
      smul_add, smul_add, smul_smul, smul_smul]
    have h1 : c k * ((2 : ℝ) ^ (m k) * bilinForm n F.f v) = bilinForm n F.f v := by
      dsimp only [c]
      rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt (zpow_pos (by norm_num) (m k))), one_mul]
    have h2 : c k * (((2 : ℝ) ^ (m k))⁻¹ * bilinForm n F.e v) =
        (c k) ^ 2 * bilinForm n F.e v := by dsimp only [c]; ring
    rw [h1, h2]
  rw [hform]
  have hterm2 : Tendsto (fun k ↦ ((c k) ^ 2 * bilinForm n F.e v) • F.f) atTop (𝓝 0) := by
    simpa only [sq, mul_zero, zero_mul, zero_smul] using
      ((hc_zero.mul hc_zero).mul_const (bilinForm n F.e v)).smul_const F.f
  have hterm3 : Tendsto (fun k ↦ c k • (F.projLorentz v).1) atTop (𝓝 0) := by
    simpa only [zero_smul] using hc_zero.smul_const (F.projLorentz v).1
  simpa only [add_zero] using (tendsto_const_nhds.add hterm2).add hterm3

/-- Counterexample showing that the literal hypothesis $\Gamma \le P_L$ (rather than
$\Gamma \le G'_L$) in Lemma L560 (`main.tex`, L560–563) does not force
$\Lambda_{\tau_{\mathrm{mod}}}(\Gamma) \subseteq Q_L$: the discrete infinite cyclic group
$\Gamma = \langle a_2 \rangle \le P_L$ generated by the central dilation $a_2 \in P_L$ is
$\tau_{\mathrm{mod}}$-regular and uniformly discrete (every nontrivial $\gamma \in \Gamma$ moves
$e$ by at least $\frac{1}{2} \|e\|$), yet $\hat{L} \in \Lambda_{\tau_{\mathrm{mod}}}(\Gamma)
\setminus Q_L$. -/
theorem counterexample_lemma_L560_parabolic {n : ℕ} (F : OppositeFrame n) :
    ∃ Γ : Subgroup (OrthogonalGroup n),
      Γ ≤ ParabolicSubgroup F.L ∧
      (∀ γ ∈ Γ, γ ≠ 1 → (1 / 2 : ℝ) * ‖F.e‖ ≤ ‖γ.1 F.e - F.e‖) ∧
      IsTauModRegular Γ ∧
      F.Lhat ∈ tauModLimitSet Γ ∧
      F.Lhat ∉ QuadricAtInfinity F.L := by
  let a : OrthogonalGroup n := F.centralDilation 2 (by norm_num)
  let Γ : Subgroup (OrthogonalGroup n) := Subgroup.zpowers a
  have ha_inj : Function.Injective (fun m : ℤ ↦ a ^ m) := fun m₁ m₂ h ↦ by
    dsimp only at h
    have he : (a ^ m₁).1 F.e = (a ^ m₂).1 F.e := by rw [h]
    rw [F.centralDilation_zpow, F.centralDilation_zpow,
      F.centralDilation_apply_e, F.centralDilation_apply_e] at he
    exact (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective
      (smul_left_injective ℝ F.e_ne_zero he)
  have hΓ_parab : Γ ≤ ParabolicSubgroup F.L :=
    Subgroup.zpowers_le.mpr ((mem_parabolicSubgroup_iff F.L a).mpr
      ((mem_leviSubgroup_iff F.L F.Lhat a).mp
        (F.centralDilation_mem_leviSubgroup 2 (by norm_num))).1)
  have hΓ_disc : ∀ γ ∈ Γ, γ ≠ 1 → (1 / 2 : ℝ) * ‖F.e‖ ≤ ‖γ.1 F.e - F.e‖ := by
    rintro γ hγ hγ1
    rcases (Subgroup.mem_zpowers_iff).mp hγ with ⟨m, rfl⟩
    have hm0 : m ≠ 0 := fun h ↦ hγ1 (by rw [h, zpow_zero])
    rw [F.centralDilation_zpow, F.centralDilation_apply_e]
    have hsub : ((2 : ℝ) ^ m) • F.e - F.e = ((2 : ℝ) ^ m - 1) • F.e := by
      rw [sub_smul, one_smul]
    rw [hsub, norm_smul, Real.norm_eq_abs]
    have habs : (1 / 2 : ℝ) ≤ |(2 : ℝ) ^ m - 1| := by
      rcases lt_or_gt_of_ne hm0 with hneg | hpos
      · have hle : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (-1 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        norm_num at hle
        rw [abs_of_neg (by linarith)]
        linarith
      · have hge : (2 : ℝ) ^ (1 : ℤ) ≤ (2 : ℝ) ^ m :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        norm_num at hge
        rw [abs_of_nonneg (by linarith)]
        linarith
    exact mul_le_mul_of_nonneg_right habs (norm_nonneg F.e)
  have hreg : IsTauModRegular Γ := by
    intro γ hinj
    choose m hm using fun k ↦ (Subgroup.mem_zpowers_iff).mp (γ k).2
    have hm_inj : Function.Injective m := fun i j hij ↦
      hinj (Subtype.ext (by rw [← hm i, ← hm j, hij]))
    by_cases hinf : { k : ℕ | 0 ≤ m k }.Infinite
    · obtain ⟨φ, hφ_mono, hm_tend⟩ := exists_strictMono_int_of_infinite_nonneg hm_inj hinf
      refine ⟨φ, F.L, F.Lhat, hφ_mono, ?_⟩
      have h_eq : (fun k ↦ F.centralDilation 2 (by norm_num) ^ (m ∘ φ) k) =
          fun k ↦ (γ (φ k) : OrthogonalGroup n) := funext fun k ↦ hm (φ k)
      rw [← h_eq]; exact tauModConvergesTo_centralDilation_zpow F hm_tend
    · have hinf_neg : { k : ℕ | 0 ≤ -m k }.Infinite := by
        refine (Set.infinite_univ.sdiff (Set.not_infinite.mp hinf)).mono fun k hk ↦ ?_
        simp only [Set.mem_sdiff, mem_univ, true_and, mem_ofPred_eq, not_le] at hk
        simp only [mem_ofPred_eq]; omega
      obtain ⟨φ, hφ_mono, hneg_tend⟩ :=
        exists_strictMono_int_of_infinite_nonneg (neg_injective.comp hm_inj) hinf_neg
      refine ⟨φ, F.Lhat, F.L, hφ_mono, ?_⟩
      have hconv := tauModConvergesTo_inv (tauModConvergesTo_centralDilation_zpow F hneg_tend)
      have h_eq : (fun k ↦ (F.centralDilation 2 (by norm_num) ^ ((Neg.neg ∘ m) ∘ φ) k)⁻¹) =
          fun k ↦ (γ (φ k) : OrthogonalGroup n) := funext fun k ↦ by
        dsimp only [Function.comp_def]; rw [zpow_neg, inv_inv, hm]
      rw [h_eq] at hconv; exact hconv
  have hLhat_mem : F.Lhat ∈ tauModLimitSet Γ := by
    let δ : ℕ → Γ := fun k ↦ ⟨a ^ (-(k : ℤ)), Subgroup.zpow_mem_zpowers a _⟩
    have hδ_inj : Function.Injective δ := fun i j hij ↦ by
      have h2 := ha_inj (congrArg Subtype.val hij); omega
    refine ⟨δ, F.L, hδ_inj, ?_⟩
    have hconv := tauModConvergesTo_inv
      (tauModConvergesTo_centralDilation_zpow F (tendsto_natCast_atTop_atTop (R := ℤ)))
    have h_eq : (fun k : ℕ ↦ (a ^ (k : ℤ))⁻¹) = fun k ↦ (δ k : OrthogonalGroup n) :=
      funext fun k ↦ (zpow_neg a (k : ℤ)).symm
    rw [h_eq] at hconv; exact hconv
  exact ⟨Γ, hΓ_parab, hΓ_disc, hreg, hLhat_mem, fun h ↦
    (areOpposite_iff_not_spanIsotropic F.L F.Lhat).mp F.areOpposite_L_Lhat
      ((mem_quadricAtInfinity_iff F.L F.Lhat).mp h)⟩

/-- The discontinuity domain
$\Omega_\Gamma = \mathrm{F}_1 \setminus \mathrm{Th}(\Lambda_{\tau_{\mathrm{mod}}}(\Gamma))$. -/
@[ext]
structure DiscontinuityDomain {n : ℕ} (Γ : Subgroup (OrthogonalGroup n)) where
  /-- The underlying isotropic line in $\mathrm{F}_1$. -/
  val : F1 n
  /-- Membership outside the thickening of the $\tau_{\mathrm{mod}}$-limit set. -/
  not_mem_thickening : val ∉ thickening (tauModLimitSet Γ)

theorem thickening_tauModLimitSet_smul_mem {n : ℕ} {Γ : Subgroup (OrthogonalGroup n)}
    {γ : OrthogonalGroup n} (hγ : γ ∈ Γ) {M : F1 n}
    (hM : M ∈ thickening (tauModLimitSet Γ)) :
    γ • M ∈ thickening (tauModLimitSet Γ) := by
  rcases (mem_thickening_iff _ M).mp hM with ⟨L', hL', hML'⟩
  exact (mem_thickening_iff _ (γ • M)).mpr
    ⟨γ • L', tauModLimitSet_smul_mem hγ hL', (smul_mem_quadricAtInfinity_iff γ L' M).mpr hML'⟩

theorem not_mem_thickening_tauModLimitSet_smul {n : ℕ} {Γ : Subgroup (OrthogonalGroup n)}
    {γ : OrthogonalGroup n} (hγ : γ ∈ Γ) {M : F1 n}
    (hM : M ∉ thickening (tauModLimitSet Γ)) :
    γ • M ∉ thickening (tauModLimitSet Γ) := fun h ↦ by
  have hback := thickening_tauModLimitSet_smul_mem (Γ.inv_mem hγ) h
  rw [inv_smul_smul] at hback; exact hM hback

noncomputable instance instTopologicalSpaceDiscontinuityDomain {n : ℕ}
    (Γ : Subgroup (OrthogonalGroup n)) : TopologicalSpace (DiscontinuityDomain Γ) :=
  TopologicalSpace.induced DiscontinuityDomain.val inferInstance

theorem DiscontinuityDomain.continuous_val {n : ℕ} (Γ : Subgroup (OrthogonalGroup n)) :
    Continuous (DiscontinuityDomain.val (Γ := Γ)) := continuous_induced_dom

noncomputable instance instSMulDiscontinuityDomain {n : ℕ} (Γ : Subgroup (OrthogonalGroup n)) :
    SMul Γ (DiscontinuityDomain Γ) where
  smul γ x := ⟨γ.1 • x.val, not_mem_thickening_tauModLimitSet_smul γ.2 x.not_mem_thickening⟩

@[simp]
theorem DiscontinuityDomain.val_smul {n : ℕ} {Γ : Subgroup (OrthogonalGroup n)}
    (γ : Γ) (x : DiscontinuityDomain Γ) :
    (γ • x).val = (γ : OrthogonalGroup n) • x.val := by rfl

noncomputable instance instMulActionDiscontinuityDomain {n : ℕ}
    (Γ : Subgroup (OrthogonalGroup n)) : MulAction Γ (DiscontinuityDomain Γ) where
  one_smul x := DiscontinuityDomain.ext (one_smul (OrthogonalGroup n) x.val)
  mul_smul γ₁ γ₂ x := DiscontinuityDomain.ext (mul_smul (γ₁ : OrthogonalGroup n) γ₂.1 x.val)

/-- Set-level proper discontinuity on the complement of
$\mathrm{Th}(\Lambda_{\tau_{\mathrm{mod}}}(\Gamma))$ for any $\tau_{\mathrm{mod}}$-regular
subgroup $\Gamma \le O(V, q)$. -/
theorem finite_inter_image_compl_thickening {n : ℕ} {Γ : Subgroup (OrthogonalGroup n)}
    (hreg : IsTauModRegular Γ) {K₁ K₂ : Set (F1 n)}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hsub₁ : K₁ ⊆ (thickening (tauModLimitSet Γ))ᶜ)
    (hsub₂ : K₂ ⊆ (thickening (tauModLimitSet Γ))ᶜ) :
    { γ : Γ | (((γ : OrthogonalGroup n) • ·) '' K₁ ∩ K₂).Nonempty }.Finite := by
  by_contra hinf
  have hinf' : { γ : Γ | (((γ : OrthogonalGroup n) • ·) '' K₁ ∩ K₂).Nonempty }.Infinite := hinf
  let e := hinf'.natEmbedding
  let γ : ℕ → Γ := fun k ↦ (e k).1
  have hγ_inj : Function.Injective γ := fun i j hij ↦ e.injective (Subtype.ext hij)
  have hmem_ex : ∀ k, ∃ M ∈ K₁, (γ k : OrthogonalGroup n) • M ∈ K₂ := fun k ↦ by
    rcases (e k).2 with ⟨y, ⟨M, hMK₁, rfl⟩, hyK₂⟩
    exact ⟨M, hMK₁, hyK₂⟩
  choose M hMK₁ hγMK₂ using hmem_ex
  obtain ⟨φ, L_plus, L_minus, hφ_mono, hconv⟩ := hreg γ hγ_inj
  have hγφ_inj : Function.Injective (fun k ↦ γ (φ k)) := hγ_inj.comp hφ_mono.injective
  have hL_plus_mem : L_plus ∈ tauModLimitSet Γ := ⟨fun k ↦ γ (φ k), L_minus, hγφ_inj, hconv⟩
  have hL_minus_mem : L_minus ∈ tauModLimitSet Γ :=
    ⟨fun k ↦ (γ (φ k))⁻¹, L_plus, inv_injective.comp hγφ_inj, tauModConvergesTo_inv hconv⟩
  obtain ⟨M₀, hM₀K₁, ψ, hψ_mono, hM_tendsto⟩ := hK₁.tendsto_subseq (fun k ↦ hMK₁ (φ k))
  have hM₀_opp : M₀ ∈ OppositeCell L_minus := by
    rw [mem_oppositeCell_iff, areOpposite_iff_not_spanIsotropic]
    intro hspan
    exact hsub₁ hM₀K₁ ((mem_thickening_iff _ M₀).mpr
      ⟨L_minus, hL_minus_mem, (mem_quadricAtInfinity_iff L_minus M₀).mpr hspan⟩)
  have hsmul_tendsto :=
    tauModConvergesTo_smul_tendsto (tauModConvergesTo_comp hconv hψ_mono) hM₀_opp hM_tendsto
  have hL_plus_K₂ : L_plus ∈ K₂ :=
    hK₂.isClosed.mem_of_tendsto hsmul_tendsto (Eventually.of_forall fun k ↦ hγMK₂ (φ (ψ k)))
  exact hsub₂ hL_plus_K₂ (subset_thickening (tauModLimitSet Γ) hL_plus_mem)

/-- Proper discontinuity of the action of a $\tau_{\mathrm{mod}}$-regular subgroup $\Gamma$ on
$\Omega_\Gamma = \mathrm{F}_1 \setminus \mathrm{Th}(\Lambda_{\tau_{\mathrm{mod}}}(\Gamma))$. -/
theorem properlyDiscontinuous_discontinuityDomain {n : ℕ} {Γ : Subgroup (OrthogonalGroup n)}
    (hreg : IsTauModRegular Γ) :
    ProperlyDiscontinuousSMul Γ (DiscontinuityDomain Γ) := by
  refine ⟨fun {K₁ K₂} hK₁ hK₂ ↦ ?_⟩
  refine (finite_inter_image_compl_thickening hreg
    (hK₁.image (DiscontinuityDomain.continuous_val Γ))
    (hK₂.image (DiscontinuityDomain.continuous_val Γ))
    (by rintro _ ⟨x, _, rfl⟩; exact x.not_mem_thickening)
    (by rintro _ ⟨x, _, rfl⟩; exact x.not_mem_thickening)).subset ?_
  rintro γ ⟨y, ⟨x, hx, rfl⟩, hy⟩
  exact ⟨(γ • x).val, ⟨x.val, ⟨x, hx, rfl⟩, rfl⟩, ⟨γ • x, hy, rfl⟩⟩

/-- For any $\tau_{\mathrm{mod}}$-regular subgroup $\Gamma \le G'_L$ with
$L \notin \Lambda_{\tau_{\mathrm{mod}}}(\Gamma)$, the thickening
$\mathrm{Th}(\Lambda_{\tau_{\mathrm{mod}}}(\Gamma))$ is a proper closed subset of $\mathrm{F}_1$
avoiding a point of $L^{\mathrm{opp}}$, and $\Gamma$ acts properly discontinuously on its open
complement $\mathrm{F}_1 \setminus \mathrm{Th}(\Lambda_{\tau_{\mathrm{mod}}}(\Gamma))$. -/
theorem prop_pd {n : ℕ} (F : OppositeFrame n) {Γ : Subgroup (OrthogonalGroup n)}
    (hΓ : Γ ≤ F.HoroballStabilizer) (hreg : IsTauModRegular Γ)
    (hL : F.L ∉ tauModLimitSet Γ) :
    thickening (tauModLimitSet Γ) ≠ Set.univ ∧
    (∃ M ∈ OppositeCell F.L, M ∉ thickening (tauModLimitSet Γ)) ∧
    IsOpen (thickening (tauModLimitSet Γ))ᶜ ∧
    ProperlyDiscontinuousSMul Γ (DiscontinuityDomain Γ) := by
  have hsub : tauModLimitSet Γ ⊆ QuadricAtInfinity F.L \ {F.L} :=
    fun M hM ↦ ⟨lemma_limitSet_subset_quadricAtInfinity F hΓ hM, fun h ↦ hL (h ▸ hM)⟩
  have hcomp : IsCompact (tauModLimitSet Γ) := isCompact_tauModLimitSet Γ
  exact ⟨lem_L3_thickening_ne_univ F.L hsub hcomp,
    lem_L3_exists_mem_oppositeCell_not_mem_thickening F.L hsub hcomp,
    (isClosed_thickening_of_isCompact hcomp).isOpen_compl,
    properlyDiscontinuous_discontinuityDomain hreg⟩

end Papers.arxiv_2301_03707
