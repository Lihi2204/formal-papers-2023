module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Wilkinson, "Weyl Group Representation
   of Billiard Trajectories for One-dimensional Hard Sphere Dynamics", arXiv:2311.00446 (v1),
   https://arxiv.org/abs/2311.00446. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2311_00446.WeylTrajectory

/-!
# Weyl Group Representation Theorem on $\mathcal{Q}$ (`arXiv:2311.00446v1`)

Formalizes Theorem 3.1 (`\label{repo}`, Section 3, Eqs. (37)--(49)) on the fundamental table
$\mathcal{Q}$ for Mark Wilkinson's preprint
*Weyl Group Representation of Billiard Trajectories for One-dimensional Hard Sphere Dynamics*
(`arXiv:2311.00446v1`).

## Main declarations

* `weylTrajectory_isBilliardTrajectory`, `weylTrajectory_initial`: proof that for
  $Z_0 \in \mathcal{G}$, the continuous Weyl extension $X$ is a billiard trajectory on
  $\mathcal{Q}$ matching initial position $Z_0.1$ and left velocity $Z_0.2$.
* `velocityMap_weylTrajectory_of_notMem`, `velocityMap_weylTrajectory_tendsto_left`: velocity
  representation formula (Eq. (46)) off $\mathcal{D}(Z_0)$ and left-continuity limit (Eq. (47))
  at every time $\tau \in \mathbb{R}$.
* `weylTrajectory_conservesMomentumAndEnergy`, `weylTrajectory_isLocalCollision`,
  `collisionTimes_weylTrajectory_eq`: momentum/energy conservation, contact locality, and exact
  identification $\mathcal{T}(X) = \mathcal{D}(Z_0)$.
* `mem_fundamentalTable_eq_diff_of_good`: uniqueness of any adjacent collision pair along
  `weylTrajectory N Z₀` for $Z_0 \in \mathcal{G}$.

## Source correspondence

* Section 3, Theorem 3.1 (`\label{repo}`, Eqs. (37)--(49)): `weylTrajectory_isBilliardTrajectory`,
  `weylTrajectory_initial`, `velocityMap_weylTrajectory_of_notMem`,
  `velocityMap_weylTrajectory_tendsto_left`, `weylTrajectory_conservesMomentumAndEnergy`,
  `weylTrajectory_isLocalCollision`, `collisionTimes_weylTrajectory_eq`.

## Implementation notes

* The proof handles both $N = 2$ origin collisions (where $\widetilde{X}$ is already continuous at
  $\tau$) and equal-velocity configurations (where $|\mathcal{D}(Z_0)| \le N(N-1)/2$) without
  needing $X_0 + \tau V_0 \neq 0$ or exact cardinality $N(N-1)/2$.
-/

namespace Papers.arxiv_2311_00446

open scoped Topology

public section

/-- At any time $\tau$ along a good trajectory, at most one pair of spheres coincides, and it
must be adjacent. -/
theorem mem_fundamentalTable_eq_diff_of_good {N : ℕ}
    {Z₀ : ConfigSpace N × ConfigSpace N} (hZ₀ : Z₀ ∈ goodInitialData N) {τ : ℝ}
    {i j : Fin N} (hij : i < j) (heq : weylTrajectory N Z₀ τ i = weylTrajectory N Z₀ τ j) :
    j.1 = i.1 + 1 ∧
      ∀ a b : Fin N, a < b → weylTrajectory N Z₀ τ a = weylTrajectory N Z₀ τ b →
        a = i ∧ b = j := by
  have hfin := finite_discontinuitySet_of_mem_goodInitialData hZ₀
  have hnot_nb : Z₀.1 + τ • Z₀.2 ∉ nonBinaryOrbit N :=
    (mem_goodInitialData_iff.mp hZ₀).2.2 τ
  have huniq : ∀ a b : Fin N, a < b →
      weylTrajectory N Z₀ τ a = weylTrajectory N Z₀ τ b → a = i ∧ b = j := by
    intro a b hab heq_ab
    by_contra hne_pair
    have hpne : (i, j) ≠ (a, b) := fun h =>
      hne_pair (by rcases Prod.mk.inj h with ⟨h1, h2⟩; exact ⟨h1.symm, h2.symm⟩)
    rw [weylTrajectory_eq_sortConfig hfin τ] at heq heq_ab
    let σ : Equiv.Perm (Fin N) := Tuple.sort fun k => (Z₀.1 + τ • Z₀.2) k
    have hX : ∀ k : Fin N, sortConfig (Z₀.1 + τ • Z₀.2) k = (Z₀.1 + τ • Z₀.2) (σ k) :=
      fun k => sortConfig_apply _ k
    rw [hX, hX] at heq
    rw [hX, hX] at heq_ab
    apply hnot_nb
    rw [mem_nonBinaryOrbit_iff]
    let p₁ := min (σ i) (σ j)
    let q₁ := max (σ i) (σ j)
    let p₂ := min (σ a) (σ b)
    let q₂ := max (σ a) (σ b)
    have hne1 : σ i ≠ σ j := σ.injective.ne (ne_of_lt hij)
    have hne2 : σ a ≠ σ b := σ.injective.ne (ne_of_lt hab)
    have hpne' : (p₁, q₁) ≠ (p₂, q₂) := by
      intro hp
      rcases Prod.mk.inj hp with ⟨hp1, hp2⟩
      have hset : ({p₁, q₁} : Finset (Fin N)) = {p₂, q₂} := by rw [hp1, hp2]
      have hs1 : ({p₁, q₁} : Finset (Fin N)) = {σ i, σ j} := by
        rcases lt_or_gt_of_ne hne1 with h | h
        · simp [p₁, q₁, min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)]
        · simp [p₁, q₁, min_eq_right (le_of_lt h), max_eq_left (le_of_lt h), Finset.pair_comm]
      have hs2 : ({p₂, q₂} : Finset (Fin N)) = {σ a, σ b} := by
        rcases lt_or_gt_of_ne hne2 with h | h
        · simp [p₂, q₂, min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)]
        · simp [p₂, q₂, min_eq_right (le_of_lt h), max_eq_left (le_of_lt h), Finset.pair_comm]
      rw [hs1, hs2] at hset
      have hi_mem : σ i ∈ ({σ a, σ b} : Finset (Fin N)) := hset ▸ Finset.mem_insert_self _ _
      have hj_mem : σ j ∈ ({σ a, σ b} : Finset (Fin N)) :=
        hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi_mem hj_mem
      rcases hi_mem with h1 | h1 <;> rcases hj_mem with h2 | h2
      · exact hne1 (h1.trans h2.symm)
      · exact hpne (Prod.ext (σ.injective h1) (σ.injective h2))
      · have : i = b := σ.injective h1
        have : j = a := σ.injective h2
        have hlt1 : i < j := hij
        have hlt2 : a < b := hab
        omega
      · exact hne1 (h1.trans h2.symm)
    have hY1 : (Z₀.1 + τ • Z₀.2) p₁ = (Z₀.1 + τ • Z₀.2) q₁ := by
      rcases lt_or_gt_of_ne hne1 with h | h
      · simp only [p₁, q₁, min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)]
        exact heq
      · simp only [p₁, q₁, min_eq_right (le_of_lt h), max_eq_left (le_of_lt h)]
        exact heq.symm
    have hY2 : (Z₀.1 + τ • Z₀.2) p₂ = (Z₀.1 + τ • Z₀.2) q₂ := by
      rcases lt_or_gt_of_ne hne2 with h | h
      · simp only [p₂, q₂, min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)]
        exact heq_ab
      · simp only [p₂, q₂, min_eq_right (le_of_lt h), max_eq_left (le_of_lt h)]
        exact heq_ab.symm
    exact ⟨p₁, q₁, p₂, q₂, min_lt_max.mpr hne1, min_lt_max.mpr hne2, hpne', hY1, hY2⟩
  refine ⟨?_, huniq⟩
  by_contra hne
  have hgt : i.1 + 1 < j.1 := by have : i.1 < j.1 := hij; omega
  let m : Fin N := ⟨i.1 + 1, by have hj2 := j.2; omega⟩
  have hmon : Monotone (weylTrajectory N Z₀ τ) := by
    rw [weylTrajectory_eq_sortConfig hfin τ]
    exact mem_fundamentalTable_iff.mp (sortConfig_mem_fundamentalTable _)
  have him : i < m := Fin.lt_def.mpr (by simp [m])
  have hmj : m < j := Fin.lt_def.mpr (by simp only [m]; exact hgt)
  have heq_im : weylTrajectory N Z₀ τ i = weylTrajectory N Z₀ τ m :=
    le_antisymm (hmon (le_of_lt him)) ((hmon (le_of_lt hmj)).trans_eq heq.symm)
  have hpair := (huniq i m him heq_im).2
  exact ne_of_lt hmj hpair

private theorem weyl_chamber_open_time_set {N : ℕ} (Z₀ : ConfigSpace N × ConfigSpace N)
    (g : weylGroupA N) :
    IsOpen {s : ℝ | Z₀.1 + s • Z₀.2 ∈ (weylAction N g).symm '' fundamentalChamber N} := by
  have heq : (weylAction N g).symm '' fundamentalChamber N =
      (weylAction N g) ⁻¹' fundamentalChamber N :=
    (weylAction N g).toEquiv.image_symm_eq_preimage (fundamentalChamber N)
  rw [heq, fundamentalChamber_eq_interior]
  exact (isOpen_interior.preimage (weylAction N g).continuous).preimage
    (continuous_const.add (continuous_id.smul continuous_const))

/-- For $Z_0 \in \mathcal{G}$, the continuous Weyl-group extension `weylTrajectory N Z₀` is a
billiard trajectory on $\mathcal{Q}$. -/
theorem weylTrajectory_isBilliardTrajectory {N : ℕ} {Z₀ : ConfigSpace N × ConfigSpace N}
    (hZ₀ : Z₀ ∈ goodInitialData N) :
    IsBilliardTrajectory N (weylTrajectory N Z₀) := by
  have hfin := finite_discontinuitySet_of_mem_goodInitialData hZ₀
  rw [isBilliardTrajectory_def, isPiecewiseAffine_def]
  refine ⟨⟨continuous_weylTrajectory hfin, hfin.toFinset, fun t ht => ?_⟩, ?_, ?_, ?_⟩
  · have ht_not : t ∉ discontinuitySet N Z₀ := fun hm => ht (hfin.mem_toFinset.mpr hm)
    rw [discontinuitySet_def, Set.mem_ofPred_eq] at ht_not
    obtain ⟨g, hg, _⟩ := existsUnique_weyl_chamber ht_not
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (weyl_chamber_open_time_set Z₀ g) t hg
    refine ⟨ε, hε, weylAction N g Z₀.1, weylAction N g Z₀.2, fun s hs => ?_⟩
    have hsm : s ∈ Metric.ball t ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hsg : Z₀.1 + s • Z₀.2 ∈ (weylAction N g).symm '' fundamentalChamber N := hball hsm
    have hs_not : s ∉ discontinuitySet N Z₀ := by
      rw [discontinuitySet_def, Set.mem_ofPred_eq]
      exact notMem_hyperplanePencil_of_mem_chamber hsg
    rw [weylTrajectory_eq_raw_of_notMem hs_not, weylRawTrajectory_eq_of_mem_chamber hsg,
      map_add, map_smul]
  · rw [isLeftRightDiff_def]
    intro τ
    obtain ⟨η, hη, gL, gR, hIccL, hIccR, _, _⟩ := weylTrajectory_local_affine hfin τ
    have hd_aff : ∀ g : weylGroupA N,
        HasDerivAt (fun s : ℝ => weylAction N g (Z₀.1 + s • Z₀.2)) (weylAction N g Z₀.2) τ := by
      intro g
      have heq : (fun s : ℝ => weylAction N g (Z₀.1 + s • Z₀.2)) =
          fun s : ℝ => weylAction N g Z₀.1 + s • weylAction N g Z₀.2 := by
        funext s; simp [map_add, map_smul]
      rw [heq]
      let c := weylAction N g Z₀.1
      simpa [c] using
        (hasDerivAt_const τ c).fun_add ((hasDerivAt_id τ).smul_const (weylAction N g Z₀.2))
    refine ⟨⟨weylAction N gL Z₀.2, ?_⟩, ⟨weylAction N gR Z₀.2, ?_⟩⟩
    · refine (hd_aff gL).hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_
        (Set.mem_Iic.mpr le_rfl)
      filter_upwards [inter_mem_nhdsWithin (Set.Iic τ) (Ioi_mem_nhds (by linarith : τ - η < τ))]
        with s hs
      exact hIccL s ⟨le_of_lt hs.2, hs.1⟩
    · refine (hd_aff gR).hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_
        (Set.mem_Ici.mpr le_rfl)
      filter_upwards [inter_mem_nhdsWithin (Set.Ici τ) (Iio_mem_nhds (by linarith : τ < τ + η))]
        with s hs
      exact hIccR s ⟨hs.1, le_of_lt hs.2⟩
  · intro t
    rw [weylTrajectory_eq_sortConfig hfin t]
    exact sortConfig_mem_fundamentalTable _
  · intro τ hnotdiff
    have hτ_mem : τ ∈ discontinuitySet N Z₀ := by
      by_contra hnot
      have hnot' : Z₀.1 + τ • Z₀.2 ∉ hyperplanePencil N := by
        simpa [discontinuitySet_def] using hnot
      let g := (existsUnique_weyl_chamber hnot').choose
      have hg := (existsUnique_weyl_chamber hnot').choose_spec.1
      have hev : (fun s => weylAction N g Z₀.1 + s • weylAction N g Z₀.2) =ᶠ[𝓝 τ]
          weylTrajectory N Z₀ := by
        filter_upwards [(weyl_chamber_open_time_set Z₀ g).mem_nhds hg] with s hs
        have hsnot : s ∉ discontinuitySet N Z₀ := by
          rw [discontinuitySet_def, Set.mem_ofPred_eq]
          exact notMem_hyperplanePencil_of_mem_chamber hs
        rw [weylTrajectory_eq_raw_of_notMem hsnot, weylRawTrajectory_eq_of_mem_chamber hs,
          map_add, map_smul]
      let c := weylAction N g Z₀.1
      have hd : HasDerivAt (fun s => weylAction N g Z₀.1 + s • weylAction N g Z₀.2)
          (weylAction N g Z₀.2) τ := by
        simpa [c] using
          (hasDerivAt_const τ c).fun_add ((hasDerivAt_id τ).smul_const (weylAction N g Z₀.2))
      exact hnotdiff (hd.congr_of_eventuallyEq hev.symm).differentiableAt
    obtain ⟨i, j, hij, heq⟩ := mem_discontinuitySet_iff.mp hτ_mem
    refine mem_tableBoundary_iff.mpr ⟨weylTrajectory_eq_sortConfig hfin τ ▸
      sortConfig_mem_fundamentalTable _, fun hint => ?_⟩
    rw [interior_fundamentalTable, Set.mem_ofPred_eq, weylTrajectory_eq_sortConfig hfin τ] at hint
    let σ : Equiv.Perm (Fin N) := Tuple.sort fun k => (Z₀.1 + τ • Z₀.2) k
    have hinj : Function.Injective (fun k => (Z₀.1 + τ • Z₀.2) (σ k)) := by
      have hinj0 : Function.Injective (fun k => sortConfig (Z₀.1 + τ • Z₀.2) k) := hint.injective
      intro a b hab
      apply hinj0
      simpa [sortConfig_apply, σ] using hab
    have heq' : (Z₀.1 + τ • Z₀.2) (σ (σ.symm i)) = (Z₀.1 + τ • Z₀.2) (σ (σ.symm j)) := by
      simpa using heq
    exact ne_of_lt hij (σ.symm.injective (hinj heq'))

/-- At $t = 0$, `weylTrajectory N Z₀` starts at $Z_0.1$ with left velocity $Z_0.2$ for
$Z_0 \in \mathcal{G}$. -/
theorem weylTrajectory_initial {N : ℕ} {Z₀ : ConfigSpace N × ConfigSpace N}
    (hZ₀ : Z₀ ∈ goodInitialData N) :
    weylTrajectory N Z₀ 0 = Z₀.1 ∧ velocityMap (weylTrajectory N Z₀) 0 = Z₀.2 := by
  have hfin := finite_discontinuitySet_of_mem_goodInitialData hZ₀
  obtain ⟨η, hη, gL, _, hIccL, _, hvL, _⟩ := weylTrajectory_local_affine hfin 0
  have hT := (mem_goodInitialData_iff.mp hZ₀).1
  have hnp := (mem_goodInitialData_iff.mp hZ₀).2.1
  have hXmon : Monotone Z₀.1 := mem_fundamentalTable_iff.mp (mem_tableTangentBundle_iff.mp hT).1
  have hVtan := (mem_tangentFiber_iff.mp (mem_tableTangentBundle_iff.mp hT).2).2
  have hex_left : ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Set.Ioo (-δ) 0,
      StrictMono (fun i : Fin N => (Z₀.1 + s • Z₀.2) i) := by
    let S : Finset (Fin N) := Finset.univ.filter fun i : Fin N =>
      ∃ hi : i.1 + 1 < N, Z₀.1 i < Z₀.1 ⟨i.1 + 1, hi⟩
    have hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ i : Fin N, ∀ hi : i.1 + 1 < N,
        Z₀.1 i < Z₀.1 ⟨i.1 + 1, hi⟩ → ∀ s ∈ Set.Ioo (-δ) 0,
          (Z₀.1 + s • Z₀.2) i < (Z₀.1 + s • Z₀.2) ⟨i.1 + 1, hi⟩ := by
      by_cases hS : S.Nonempty
      · let gap : Fin N → ℝ := fun i =>
          if hi : i.1 + 1 < N then
            (Z₀.1 ⟨i.1 + 1, hi⟩ - Z₀.1 i) / (1 + |Z₀.2 i - Z₀.2 ⟨i.1 + 1, hi⟩|)
          else 1
        have hgap_pos : ∀ i ∈ S, 0 < gap i := by
          intro i hiS
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hiS
          rcases hiS with ⟨hi, hlt⟩
          simp only [gap, hi, ↓reduceDIte]
          exact div_pos (sub_pos.mpr hlt) (by positivity)
        let δ : ℝ := S.inf' hS gap
        have hδpos : 0 < δ := (Finset.lt_inf'_iff hS).2 hgap_pos
        refine ⟨δ, hδpos, fun i hi hlt s hs => ?_⟩
        have hle : δ ≤ gap i := Finset.inf'_le gap (by simp [S, hi, hlt])
        simp only [gap, hi, ↓reduceDIte] at hle
        have hden : 0 < 1 + |Z₀.2 i - Z₀.2 ⟨i.1 + 1, hi⟩| := by positivity
        have hmul : δ * (1 + |Z₀.2 i - Z₀.2 ⟨i.1 + 1, hi⟩|) ≤ Z₀.1 ⟨i.1 + 1, hi⟩ - Z₀.1 i :=
          (le_div_iff₀ hden).mp hle
        have hsabs : |s| < δ := abs_lt.mpr ⟨hs.1, by linarith [hs.2, hδpos]⟩
        have hdiff : |s * (Z₀.2 i - Z₀.2 ⟨i.1 + 1, hi⟩)| < Z₀.1 ⟨i.1 + 1, hi⟩ - Z₀.1 i := by
          rw [abs_mul]
          have h1 : |s| * |Z₀.2 i - Z₀.2 ⟨i.1 + 1, hi⟩| ≤
              δ * |Z₀.2 i - Z₀.2 ⟨i.1 + 1, hi⟩| :=
            mul_le_mul_of_nonneg_right (le_of_lt hsabs) (abs_nonneg _)
          linarith
        have hlt2 := (abs_lt.mp hdiff).2
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hS
        refine ⟨1, one_pos, fun i hi hlt => ?_⟩
        exfalso
        have : i ∈ S := by simp [S, hi, hlt]
        rw [hS] at this
        exact Finset.notMem_empty _ this
    obtain ⟨δ, hδpos, hstep⟩ := hδ
    refine ⟨δ, hδpos, fun s hs => ?_⟩
    have hadj : ∀ i : Fin N, ∀ hi : i.1 + 1 < N,
        (Z₀.1 + s • Z₀.2) i < (Z₀.1 + s • Z₀.2) ⟨i.1 + 1, hi⟩ := by
      intro i hi
      have hle_i : (i : Fin N) ≤ ⟨i.1 + 1, hi⟩ := Fin.le_def.mpr (Nat.le_succ i.1)
      rcases eq_or_lt_of_le (hXmon hle_i) with heq | hlt
      · have hge := hVtan i hi heq
        have hne := (hnp i ⟨i.1 + 1, hi⟩ (Nat.lt_succ_self i.1)).resolve_left (not_not.mpr heq)
        have hgt : Z₀.2 ⟨i.1 + 1, hi⟩ < Z₀.2 i := lt_of_le_of_ne (by linarith) hne.symm
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, heq]
        nlinarith [hs.2]
      · exact hstep i hi hlt s hs
    intro a b hab
    have hind : ∀ d : ℕ, ∀ u v : Fin N, (v : ℕ) = (u : ℕ) + d + 1 →
        (Z₀.1 + s • Z₀.2) u < (Z₀.1 + s • Z₀.2) v := by
      intro d
      induction d with
      | zero =>
        intro u v huv
        have hlt : u.1 + 1 < N := by have := v.2; omega
        have hv : v = ⟨u.1 + 1, hlt⟩ := Fin.ext huv
        rw [hv]
        exact hadj u hlt
      | succ d ih =>
        intro u v huv
        have hm_lt : u.1 + d + 1 < N := by have := v.2; omega
        let m : Fin N := ⟨u.1 + d + 1, hm_lt⟩
        have h1 := ih u m rfl
        have hm1_lt : m.1 + 1 < N := by have := v.2; simp only [m]; omega
        have hv : v = ⟨m.1 + 1, hm1_lt⟩ := Fin.ext (by simp [m, huv, Nat.add_assoc])
        rw [hv]
        exact h1.trans (hadj m hm1_lt)
    exact hind (b.1 - a.1 - 1) a b (by omega)
  obtain ⟨δ, hδpos, hstrict⟩ := hex_left
  let s₀ : ℝ := -(min η δ) / 2
  have hmin : 0 < min η δ := lt_min hη hδpos
  have hs₀_Ioo : s₀ ∈ Set.Ioo (-δ) 0 :=
    ⟨by dsimp only [s₀]; linarith [min_le_right η δ], by dsimp only [s₀]; linarith⟩
  have hs₀_Icc : s₀ ∈ Set.Icc (0 - η) 0 :=
    ⟨by dsimp only [s₀]; linarith [min_le_left η δ], by dsimp only [s₀]; linarith⟩
  have hst := hstrict s₀ hs₀_Ioo
  have hg1 : gL = 1 := by
    have hs_not : s₀ ∉ discontinuitySet N Z₀ := by
      intro hd
      rw [discontinuitySet_def, Set.mem_ofPred_eq, mem_hyperplanePencil_iff_not_injective] at hd
      exact hd hst.injective
    have hs_not' : Z₀.1 + s₀ • Z₀.2 ∉ hyperplanePencil N := by
      simpa [discontinuitySet_def] using hs_not
    have hs_raw := hIccL s₀ hs₀_Icc
    have hch1 : Z₀.1 + s₀ • Z₀.2 ∈ (weylAction N 1).symm '' fundamentalChamber N := by
      refine ⟨Z₀.1 + s₀ • Z₀.2, mem_fundamentalChamber_iff.mpr hst, ?_⟩
      apply (weylAction N 1).injective
      rw [LinearIsometryEquiv.apply_symm_apply, weylAction_one]
    have hs_eq : weylTrajectory N Z₀ s₀ = Z₀.1 + s₀ • Z₀.2 := by
      rw [weylTrajectory_eq_raw_of_notMem hs_not]
      exact (weylRawTrajectory_eq_of_mem_chamber hch1).trans (weylAction_one _)
    have hmem_gL : Z₀.1 + s₀ • Z₀.2 ∈ (weylAction N gL).symm '' fundamentalChamber N := by
      refine ⟨weylTrajectory N Z₀ s₀, ?_, ?_⟩
      · rw [hs_eq]
        exact mem_fundamentalChamber_iff.mpr hst
      · rw [hs_raw, LinearIsometryEquiv.symm_apply_apply]
    exact (existsUnique_weyl_chamber hs_not').unique hmem_gL hch1
  have h0 := hIccL 0 ⟨by linarith, le_rfl⟩
  rw [hg1, weylAction_one, zero_smul, add_zero] at h0
  rw [hg1, weylAction_one] at hvL
  exact ⟨h0, hvL⟩

/-- Velocity representation off $\mathcal{D}(Z_0)$ for `weylTrajectory N Z₀`. -/
theorem velocityMap_weylTrajectory_of_notMem {N : ℕ} {Z₀ : ConfigSpace N × ConfigSpace N}
    (hZ₀ : Z₀ ∈ goodInitialData N) {t : ℝ} (ht : t ∉ discontinuitySet N Z₀) :
    velocityMap (weylTrajectory N Z₀) t =
      ∑ g : weylGroupA N,
        Set.indicator ((weylAction N g).symm '' fundamentalChamber N)
          (fun _ => weylAction N g Z₀.2) (Z₀.1 + t • Z₀.2) := by
  have hfin := finite_discontinuitySet_of_mem_goodInitialData hZ₀
  have ht' : Z₀.1 + t • Z₀.2 ∉ hyperplanePencil N := by
    simpa [discontinuitySet_def] using ht
  obtain ⟨g, hg, _⟩ := existsUnique_weyl_chamber ht'
  obtain ⟨η, hη, gL, _, hIccL, _, hvL, _⟩ := weylTrajectory_local_affine hfin t
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (weyl_chamber_open_time_set Z₀ g) t hg
  let δ := min η ε / 2
  have hmin : 0 < min η ε := lt_min hη hε
  have hδ : 0 < δ := half_pos hmin
  let s := t - δ
  have hs_ball : s ∈ Metric.ball t ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by dsimp only [s, δ]; linarith [min_le_right η ε], by dsimp only [s, δ]; linarith⟩
  have hsg : Z₀.1 + s • Z₀.2 ∈ (weylAction N g).symm '' fundamentalChamber N := hball hs_ball
  have hs_not : s ∉ discontinuitySet N Z₀ := by
    rw [discontinuitySet_def, Set.mem_ofPred_eq]
    exact notMem_hyperplanePencil_of_mem_chamber hsg
  have hs_not' : Z₀.1 + s • Z₀.2 ∉ hyperplanePencil N := notMem_hyperplanePencil_of_mem_chamber hsg
  have hs_Icc : s ∈ Set.Icc (t - η) t :=
    ⟨by dsimp only [s, δ]; linarith [min_le_left η ε], by dsimp only [s, δ]; linarith⟩
  have hraw := hIccL s hs_Icc
  rw [weylTrajectory_eq_raw_of_notMem hs_not, weylRawTrajectory_eq_of_mem_chamber hsg] at hraw
  have hmem_gL : Z₀.1 + s • Z₀.2 ∈ (weylAction N gL).symm '' fundamentalChamber N := by
    refine ⟨weylAction N g (Z₀.1 + s • Z₀.2), ?_, ?_⟩
    · obtain ⟨W, hW, hEq⟩ := hsg
      have h1 : weylAction N g (Z₀.1 + s • Z₀.2) = W := by
        rw [← hEq, LinearIsometryEquiv.apply_symm_apply]
      exact h1 ▸ hW
    · rw [hraw, LinearIsometryEquiv.symm_apply_apply]
  have hgL : gL = g := (existsUnique_weyl_chamber hs_not').unique hmem_gL hsg
  rw [hvL, hgL, Finset.sum_eq_single g]
  · simp [hg]
  · intro h _ hne
    have hnot : Z₀.1 + t • Z₀.2 ∉ (weylAction N h).symm '' fundamentalChamber N :=
      Set.disjoint_left.mp (pairwiseDisjoint_weylChambers N hne.symm) hg
    simp [hnot]
  · intro hmem
    exact absurd (Finset.mem_univ g) hmem

/-- Left-continuity of the velocity map of `weylTrajectory N Z₀`: at every $\tau \in \mathbb{R}$,
$\lim_{t \uparrow \tau} V(t) = V(\tau)$. -/
theorem velocityMap_weylTrajectory_tendsto_left {N : ℕ} {Z₀ : ConfigSpace N × ConfigSpace N}
    (hZ₀ : Z₀ ∈ goodInitialData N) (τ : ℝ) :
    Filter.Tendsto (velocityMap (weylTrajectory N Z₀)) (𝓝[<] τ)
      (𝓝 (velocityMap (weylTrajectory N Z₀) τ)) := by
  have hfin := finite_discontinuitySet_of_mem_goodInitialData hZ₀
  obtain ⟨η, hη, gL, _, hIccL, _, hvL, _⟩ := weylTrajectory_local_affine hfin τ
  have hev : velocityMap (weylTrajectory N Z₀) =ᶠ[𝓝[<] τ]
      fun _ => velocityMap (weylTrajectory N Z₀) τ := by
    filter_upwards [inter_mem_nhdsWithin (Set.Iio τ) (Ioi_mem_nhds (by linarith : τ - η < τ))]
      with t ht
    have hIoo : Set.Ioo (τ - η) τ ∈ 𝓝 t := IsOpen.mem_nhds isOpen_Ioo ⟨ht.2, ht.1⟩
    have haff_ev : weylTrajectory N Z₀ =ᶠ[𝓝 t]
        fun s : ℝ => weylAction N gL Z₀.1 + s • weylAction N gL Z₀.2 := by
      filter_upwards [hIoo] with s hs
      simpa [map_add, map_smul] using hIccL s ⟨le_of_lt hs.1, le_of_lt hs.2⟩
    have hd_aff : HasDerivAt (fun s : ℝ => weylAction N gL Z₀.1 + s • weylAction N gL Z₀.2)
        (weylAction N gL Z₀.2) t := by
      let c := weylAction N gL Z₀.1
      simpa [c] using
        (hasDerivAt_const t c).fun_add ((hasDerivAt_id t).smul_const (weylAction N gL Z₀.2))
    have hvt : velocityMap (weylTrajectory N Z₀) t = weylAction N gL Z₀.2 :=
      velocityMap_eq_of_hasDerivWithinAt
        (hd_aff.congr_of_eventuallyEq haff_ev).hasDerivWithinAt
    rw [hvt, hvL]
  exact tendsto_const_nhds.congr' hev.symm

/-- Conservation of total linear momentum and kinetic energy for `weylTrajectory N Z₀`. -/
theorem weylTrajectory_conservesMomentumAndEnergy {N : ℕ}
    {Z₀ : ConfigSpace N × ConfigSpace N} (hZ₀ : Z₀ ∈ goodInitialData N) :
    ConservesMomentumAndEnergy (weylTrajectory N Z₀) := by
  have hfin := finite_discontinuitySet_of_mem_goodInitialData hZ₀
  have hinit := (weylTrajectory_initial hZ₀).2
  rw [conservesMomentumAndEnergy_def]
  intro t
  obtain ⟨_, _, gL, _, _, _, hvL, _⟩ := weylTrajectory_local_affine hfin t
  rw [hvL, hinit]
  refine ⟨?_, ?_⟩
  · obtain ⟨σ, rfl⟩ := (permMulEquivWeylGroupA N).surjective gL
    rw [weylAction_perm, inner_onesVec_eq_sum, inner_onesVec_eq_sum]
    simp only [permAction_apply]
    exact Equiv.sum_comp σ.symm (fun k => Z₀.2 k)
  · simp [(weylAction N gL).norm_map]

/-- Contact locality for `weylTrajectory N Z₀`. -/
theorem weylTrajectory_isLocalCollision {N : ℕ} {Z₀ : ConfigSpace N × ConfigSpace N}
    (hZ₀ : Z₀ ∈ goodInitialData N) :
    IsLocalCollision N (weylTrajectory N Z₀) := by
  have hfin := finite_discontinuitySet_of_mem_goodInitialData hZ₀
  rw [isLocalCollision_def]
  intro τ k hk
  obtain ⟨η, hη, gL, gR, hIccL, hIccR, hvL, hvR⟩ := weylTrajectory_local_affine hfin τ
  rw [hvL, hvR]
  obtain ⟨σL, rfl⟩ := (permMulEquivWeylGroupA N).surjective gL
  obtain ⟨σR, rfl⟩ := (permMulEquivWeylGroupA N).surjective gR
  rw [weylAction_perm, weylAction_perm, permAction_apply, permAction_apply]
  have hLτ := hIccL τ ⟨by linarith, le_rfl⟩
  have hRτ := hIccR τ ⟨le_rfl, by linarith⟩
  have heq_coords : (Z₀.1 + τ • Z₀.2) (σL.symm k) = (Z₀.1 + τ • Z₀.2) (σR.symm k) := by
    have hL : weylTrajectory N Z₀ τ k = (Z₀.1 + τ • Z₀.2) (σL.symm k) := by
      simpa [weylAction_perm, permAction_apply] using congrArg (fun v : ConfigSpace N => v k) hLτ
    have hR : weylTrajectory N Z₀ τ k = (Z₀.1 + τ • Z₀.2) (σR.symm k) := by
      simpa [weylAction_perm, permAction_apply] using congrArg (fun v : ConfigSpace N => v k) hRτ
    exact hL.symm.trans hR
  have hidx_eq : σL.symm k = σR.symm k := by
    by_contra hne
    let j : Fin N := σL (σR.symm k)
    have hjk : j ≠ k := by
      intro hj
      apply hne
      calc
        σL.symm k = σL.symm (σL (σR.symm k)) := congrArg σL.symm hj.symm
        _ = σR.symm k := Equiv.symm_apply_apply σL _
    have hjval : weylTrajectory N Z₀ τ j = weylTrajectory N Z₀ τ k := by
      have hLj : weylTrajectory N Z₀ τ j = (Z₀.1 + τ • Z₀.2) (σL.symm j) := by
        simpa [weylAction_perm, permAction_apply] using congrArg (fun v : ConfigSpace N => v j) hLτ
      have hLk : weylTrajectory N Z₀ τ k = (Z₀.1 + τ • Z₀.2) (σL.symm k) := by
        simpa [weylAction_perm, permAction_apply] using congrArg (fun v : ConfigSpace N => v k) hLτ
      rw [hLj, hLk]
      simp only [j, Equiv.symm_apply_apply]
      exact heq_coords.symm
    exact hk j hjk hjval
  rw [hidx_eq]

/-- Collision times of `weylTrajectory N Z₀` agree exactly with $\mathcal{D}(Z_0)$ for
$Z_0 \in \mathcal{G}$. -/
theorem collisionTimes_weylTrajectory_eq {N : ℕ} {Z₀ : ConfigSpace N × ConfigSpace N}
    (hZ₀ : Z₀ ∈ goodInitialData N) :
    collisionTimes N (weylTrajectory N Z₀) = discontinuitySet N Z₀ := by
  have hfin := finite_discontinuitySet_of_mem_goodInitialData hZ₀
  ext τ
  rw [mem_collisionTimes_iff]
  constructor
  · intro hbd
    obtain ⟨_, i, hi, heq⟩ := mem_tableBoundary_iff_exists_adj.mp hbd
    rw [weylTrajectory_eq_sortConfig hfin τ, sortConfig_apply, sortConfig_apply] at heq
    let σ : Equiv.Perm (Fin N) := Tuple.sort fun k => (Z₀.1 + τ • Z₀.2) k
    have hne : σ i ≠ σ ⟨i.1 + 1, hi⟩ :=
      σ.injective.ne (Fin.ne_of_lt (Nat.lt_succ_self i.1))
    rw [discontinuitySet_def, Set.mem_ofPred_eq, mem_hyperplanePencil_iff_not_injective]
    intro hinj
    exact hne (hinj heq)
  · intro hd
    obtain ⟨i, j, hij, heq⟩ := mem_discontinuitySet_iff.mp hd
    refine mem_tableBoundary_iff.mpr ⟨weylTrajectory_eq_sortConfig hfin τ ▸
      sortConfig_mem_fundamentalTable _, fun hint => ?_⟩
    rw [interior_fundamentalTable, Set.mem_ofPred_eq, weylTrajectory_eq_sortConfig hfin τ] at hint
    let σ : Equiv.Perm (Fin N) := Tuple.sort fun k => (Z₀.1 + τ • Z₀.2) k
    have hinj : Function.Injective (fun k => (Z₀.1 + τ • Z₀.2) (σ k)) := by
      have hinj0 : Function.Injective (fun k => sortConfig (Z₀.1 + τ • Z₀.2) k) := hint.injective
      intro a b hab
      apply hinj0
      simpa [sortConfig_apply, σ] using hab
    have heq' : (Z₀.1 + τ • Z₀.2) (σ (σ.symm i)) = (Z₀.1 + τ • Z₀.2) (σ (σ.symm j)) := by
      simpa using heq
    exact ne_of_lt hij (σ.symm.injective (hinj heq'))

end

end Papers.arxiv_2311_00446
