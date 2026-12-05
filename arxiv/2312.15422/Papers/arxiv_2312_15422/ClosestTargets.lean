module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuyuki Sekitani, Yu Zhao, "Closest
   targets in Russell graph measure of strongly monotonic efficiency for an extended facet
   production possibility set", arXiv:2312.15422v1, https://arxiv.org/abs/2312.15422. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15422.MaxRussell

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximum Russell Graph Measure: Strong Monotonicity and Closest Targets

This module completes the theoretical analysis of the maximum Russell graph efficiency measure
$G(\bm{x}, \bm{y})$ over the extended facet production possibility set $P_{\mathrm{EXFA}}$ under
standard Lean axioms:

1. **Strong-frontier attainment at optimal axial candidates**:
   `axial_opt_mem_stronglyEfficientFrontier` and `weakMaxRM_eq_max_pos_axial` showing that the
   axial contraction ratio $\theta'_i$ attaining
   $G^w(\bm{x}, \bm{y})$ is strictly positive and yields a projection on
   $\partial^s(P_{\mathrm{EXFA}})$.
2. **Equality $G^w = G$ and strong monotonicity**: `exists_isMaxRMOptimal_and_eq_weakMaxRM`,
   `weakMaxRM_eq_maxRM`, `maxRM_pos_and_le_one` ($0 < G(\bm{x}, \bm{y}) \le 1$), and
   `maxRM_strict_anti_of_dominates` proving strong monotonicity of $G$ on
   $P_{\mathrm{EXFA}} \cap \mathbb{R}^{m+s}_{++}$ (and on $P \cap \mathbb{R}^{m+s}_{++}$ via
   `vrsPPS_fdef_maxRM_eq_and_mono`).
3. **Commensurable Hölder distance representation and closest-target property**:
   `holderInputDist` ($D^-$), `holderOutputDist` ($D^+$), `outputLeastDistIneff_eq_holderOutputDist`
   ($H^+ = D^+$), axial characterizations `holderInputDist_eq_one_sub_max` and
   `holderOutputDist_eq_min_sub_one`, the closed-form formula `maxRM_eq_holderDist_formula`,
   `IsInputClosestTarget`, `IsOutputClosestTarget`, and
   `maxRMOptimal_closest_target_and_not_freeLunch`.

## Main declarations

- `axial_opt_mem_stronglyEfficientFrontier`, `weakMaxRM_eq_max_pos_axial`
- `exists_isMaxRMOptimal_and_eq_weakMaxRM`, `weakMaxRM_eq_maxRM`, `maxRM_pos_and_le_one`,
  `maxRM_strict_anti_of_dominates`, `vrsPPS_fdef_maxRM_eq_and_mono`
- `holderInputDist`, `holderOutputDist`, `outputLeastDistIneff_eq_holderOutputDist`,
  `holderInputDist_eq_one_sub_max`, `holderOutputDist_eq_min_sub_one`,
  `maxRM_eq_holderDist_formula`
- `IsInputClosestTarget`, `IsOutputClosestTarget`,
  `maxRMOptimal_closest_target_and_not_freeLunch`

## Source correspondence

- Source: Kazuyuki Sekitani and Yu Zhao, `arXiv:2312.15422v1` (`JORS_checked2.tex`)
- `\label{Le3.2}`, `\label{eqGw1}`: `axial_opt_mem_stronglyEfficientFrontier`,
  `weakMaxRM_eq_max_pos_axial`
- `\label{Th3.3}`: `exists_isMaxRMOptimal_and_eq_weakMaxRM`, `weakMaxRM_eq_maxRM`,
  `maxRM_strict_anti_of_dominates`, `vrsPPS_fdef_maxRM_eq_and_mono`
- `\label{D-}`, `\label{D+}`: `holderInputDist`, `holderOutputDist`,
  `outputLeastDistIneff_eq_holderOutputDist`, `holderInputDist_eq_one_sub_max`,
  `holderOutputDist_eq_min_sub_one`
- `\label{Th3.4}`: `maxRM_eq_holderDist_formula`
- `\label{Co3.5}`: `IsInputClosestTarget`, `IsOutputClosestTarget`,
  `maxRMOptimal_closest_target_and_not_freeLunch`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_15422

/-! ### 1. Strong-frontier attainment at optimal axial candidates -/

section AxialStrongFrontier

variable {K m s : ℕ}

private lemma sub_smul_single_apply (x : Fin m → ℝ) (i : Fin m) (c : ℝ) (j : Fin m) :
    (x - c • (Pi.single i 1 : Fin m → ℝ)) j = if j = i then x i - c else x j := by
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split_ifs with h <;> simp [h]

private lemma add_smul_single_apply (y : Fin s → ℝ) (r : Fin s) (c : ℝ) (q : Fin s) :
    (y + c • (Pi.single r 1 : Fin s → ℝ)) q = if q = r then y r + c else y q := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split_ifs with h <;> simp [h]

private lemma dotProduct_sub_smul_single (v x : Fin m → ℝ) (i : Fin m) (c : ℝ) :
    v ⬝ᵥ (x - c • Pi.single i 1) = v ⬝ᵥ x - c * v i := by
  simp only [dotProduct]
  have heq : (∑ j : Fin m, v j * (x - c • (Pi.single i 1 : Fin m → ℝ)) j) =
      ∑ j : Fin m, (v j * x j - if j = i then c * v i else 0) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sub_smul_single_apply]
    by_cases hj : j = i
    · subst hj; simp; ring
    · simp [hj]
  rw [heq, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]

private lemma dotProduct_add_smul_single (u y : Fin s → ℝ) (r : Fin s) (c : ℝ) :
    u ⬝ᵥ (y + c • Pi.single r 1) = u ⬝ᵥ y + c * u r := by
  simp only [dotProduct]
  have heq : (∑ q : Fin s, u q * (y + c • (Pi.single r 1 : Fin s → ℝ)) q) =
      ∑ q : Fin s, (u q * y q + if q = r then c * u r else 0) := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [add_smul_single_apply]
    by_cases hq : q = r
    · subst hq; simp; ring
    · simp [hq]
  rw [heq, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]

/-- **Strong-frontier attainment of optimal axial candidates**:
1) If $G^w(\bm{x}, \bm{y}) = g(\bm{e} - (1 - \theta'_i)\bm{e}_i, \bm{e})$, then
   $(\bm{x} - (1 - \theta'_i)x_i\bm{e}_i, \bm{y}) \in \partial^s(P_{\mathrm{EXFA}})$ and
   $\theta'_i > 0$.
2) If $G^w(\bm{x}, \bm{y}) = g(\bm{e}, \bm{e} + (\phi'_r - 1)\bm{e}_r)$, then
   $(\bm{x}, \bm{y} + (\phi'_r - 1)y_r\bm{e}_r) \in \partial^s(P_{\mathrm{EXFA}})$. -/
theorem axial_opt_mem_stronglyEfficientFrontier (hK : 0 < K) (hm : 0 < m) (hs : 0 < s)
    {V : Fin K → Fin m → ℝ} {U : Fin K → Fin s → ℝ} {psi : Fin K → ℝ}
    (hV : ∀ k i, 0 < V k i) (hU : ∀ k r, 0 < U k r)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hp : (x, y) ∈ exfaPPS V U psi)
    (hx : ∀ i, 0 < x i) (hy : ∀ r, 0 < y r) :
    let Q := exfaPPS V U psi
    let theta' := axialInputMin Q x y
    let phi' := axialOutputMax Q x y
    (∀ i : Fin m,
      weakMaxRM Q x y =
          russellObj (fun j ↦ if j = i then theta' i else 1) (fun _ : Fin s ↦ (1 : ℝ)) →
        (x - ((1 - theta' i) * x i) • Pi.single i 1, y) ∈ stronglyEfficientFrontier Q ∧
          0 < theta' i) ∧
    (∀ r : Fin s,
      weakMaxRM Q x y =
          russellObj (fun _ : Fin m ↦ (1 : ℝ)) (fun q ↦ if q = r then phi' r else 1) →
        (x, y + ((phi' r - 1) * y r) • Pi.single r 1) ∈ stronglyEfficientFrontier Q) := by
  intro Q theta' phi'
  have hms : 0 < m + s := by omega
  have hms_pos : (0 : ℝ) < (m : ℝ) + s := by exact_mod_cast hms
  refine ⟨fun i hi ↦ ?_, fun r _ ↦ axialOutputMax_mem_stronglyEfficientFrontier hK hs hV hU hp hy r⟩
  have hpos : 0 < theta' i := by
    by_contra hle
    have hbi := axialInputMin_bounds_and_mem hK hV hp hx i
    have h0 : theta' i = 0 := le_antisymm (not_lt.mp hle) hbi.1
    have hgw_eq : weakMaxRM Q x y = ((m : ℝ) + s - 1) / ((m : ℝ) + s) := by
      rw [hi, russellObj_axial_input_eq hms, h0, add_zero]
    let r₀ : Fin s := ⟨0, hs⟩
    have hphi_pos : 0 < phi' r₀ :=
      lt_of_lt_of_le zero_lt_one (isGreatest_axialOutputMax_exfaPPS hK hU hp hy r₀).1.1
    have hlt : weakMaxRM Q x y <
        russellObj (fun _ : Fin m ↦ (1 : ℝ)) (fun q ↦ if q = r₀ then phi' r₀ else 1) := by
      rw [hgw_eq, russellObj_axial_output_eq hms]
      exact div_lt_div_of_pos_right (by linarith [inv_pos.mpr hphi_pos]) hms_pos
    have hle_max :
        russellObj (fun _ : Fin m ↦ (1 : ℝ)) (fun q ↦ if q = r₀ then phi' r₀ else 1) ≤
          weakMaxRM Q x y := by
      rw [weakMaxRM_eq_max_axial hK hm hs hV hU hp hx hy]
      exact (Finset.le_sup'
        (fun r ↦ russellObj (fun _ : Fin m ↦ (1 : ℝ)) (fun q ↦ if q = r then phi' r else 1))
        (Finset.mem_univ r₀)).trans (le_max_right _ _)
    linarith
  exact ⟨axialInputMin_mem_stronglyEfficientFrontier_of_pos hK hs hV hU hp hx hpos, hpos⟩

/-- Positive-input restriction of the single-item formula for $G^w(\bm{x}, \bm{y})$. -/
theorem weakMaxRM_eq_max_pos_axial (hK : 0 < K) (hm : 0 < m) (hs : 0 < s)
    {V : Fin K → Fin m → ℝ} {U : Fin K → Fin s → ℝ} {psi : Fin K → ℝ}
    (hV : ∀ k i, 0 < V k i) (hU : ∀ k r, 0 < U k r)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hp : (x, y) ∈ exfaPPS V U psi)
    (hx : ∀ i, 0 < x i) (hy : ∀ r, 0 < y r) :
    let Q := exfaPPS V U psi
    let theta' := axialInputMin Q x y
    let phi' := axialOutputMax Q x y
    weakMaxRM Q x y = max
      (sSup {val : ℝ | ∃ i : Fin m, 0 < theta' i ∧
        val = russellObj (fun j ↦ if j = i then theta' i else 1) (fun _ : Fin s ↦ (1 : ℝ))})
      (Finset.univ.sup' ⟨⟨0, hs⟩, Finset.mem_univ _⟩ fun r ↦
        russellObj (fun _ : Fin m ↦ (1 : ℝ)) (fun q ↦ if q = r then phi' r else 1)) := by
  intro Q theta' phi'
  have hms : 0 < m + s := by omega
  have hms_pos : (0 : ℝ) < (m : ℝ) + s := by exact_mod_cast hms
  rw [weakMaxRM_eq_max_axial hK hm hs hV hU hp hx hy]
  let A := Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun i ↦
    russellObj (fun j ↦ if j = i then theta' i else 1) (fun _ : Fin s ↦ (1 : ℝ))
  let Apos := sSup {val : ℝ | ∃ i : Fin m, 0 < theta' i ∧
    val = russellObj (fun j ↦ if j = i then theta' i else 1) (fun _ : Fin s ↦ (1 : ℝ))}
  let B := Finset.univ.sup' ⟨⟨0, hs⟩, Finset.mem_univ _⟩ fun r ↦
    russellObj (fun _ : Fin m ↦ (1 : ℝ)) (fun q ↦ if q = r then phi' r else 1)
  have hB_gt : ((m : ℝ) + s - 1) / ((m : ℝ) + s) < B := by
    let r₀ : Fin s := ⟨0, hs⟩
    have hphi_pos : 0 < phi' r₀ :=
      lt_of_lt_of_le zero_lt_one (isGreatest_axialOutputMax_exfaPPS hK hU hp hy r₀).1.1
    have h1 : ((m : ℝ) + s - 1) / ((m : ℝ) + s) <
        russellObj (fun _ : Fin m ↦ (1 : ℝ)) (fun q ↦ if q = r₀ then phi' r₀ else 1) := by
      rw [russellObj_axial_output_eq hms]
      exact div_lt_div_of_pos_right (by linarith [inv_pos.mpr hphi_pos]) hms_pos
    have h2 :
        russellObj (fun _ : Fin m ↦ (1 : ℝ)) (fun q ↦ if q = r₀ then phi' r₀ else 1) ≤ B :=
      Finset.le_sup'
        (fun r ↦ russellObj (fun _ : Fin m ↦ (1 : ℝ)) (fun q ↦ if q = r then phi' r else 1))
        (Finset.mem_univ r₀)
    exact h1.trans_le h2
  have hApos_le_A : Apos ≤ A := by
    by_cases hne : {val : ℝ | ∃ i : Fin m, 0 < theta' i ∧
        val = russellObj (fun j ↦ if j = i then theta' i else 1)
          (fun _ : Fin s ↦ (1 : ℝ))}.Nonempty
    · refine csSup_le hne ?_
      rintro _ ⟨i, _, rfl⟩
      exact Finset.le_sup'
        (fun j ↦ russellObj (fun l ↦ if l = j then theta' j else 1) (fun _ : Fin s ↦ (1 : ℝ)))
        (Finset.mem_univ i)
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      simp only [Apos, hne, Real.sSup_empty]
      exact russellObj_nonneg_of_bounds (fun j ↦ by
        by_cases hj : j = ⟨0, hm⟩
        · simp only [hj, ↓reduceIte]
          exact (axialInputMin_bounds_and_mem hK hV hp hx ⟨0, hm⟩).1
        · simp [hj]) (fun _ ↦ zero_lt_one) |>.trans
        (Finset.le_sup'
          (fun j ↦ russellObj (fun l ↦ if l = j then theta' j else 1)
            (fun _ : Fin s ↦ (1 : ℝ)))
          (Finset.mem_univ ⟨0, hm⟩))
  refine le_antisymm (max_le ?_ (le_max_right _ _))
    (max_le (hApos_le_A.trans (le_max_left _ _)) (le_max_right _ _))
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup'
    (⟨⟨0, hm⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin m)).Nonempty)
    fun i ↦ russellObj (fun j ↦ if j = i then theta' i else 1) (fun _ : Fin s ↦ (1 : ℝ))
  rcases (axialInputMin_bounds_and_mem hK hV hp hx i₀).1.eq_or_lt with h0 | hpos
  · have h0' : theta' i₀ = 0 := h0.symm
    have hA_eq : A = ((m : ℝ) + s - 1) / ((m : ℝ) + s) := by
      dsimp only [A]
      rw [hi₀, russellObj_axial_input_eq hms, h0', add_zero]
    exact (hA_eq ▸ hB_gt.le).trans (le_max_right _ _)
  · have hpos' : 0 < theta' i₀ := hpos
    refine le_max_of_le_left (le_csSup ⟨1, ?_⟩ ⟨i₀, hpos', hi₀⟩)
    rintro _ ⟨i, _, rfl⟩
    exact russellObj_le_one_of_bounds (fun j ↦ by
      by_cases hj : j = i
      · simp only [hj, ↓reduceIte]
        exact (axialInputMin_bounds_and_mem hK hV hp hx i).2.1
      · simp [hj]) (fun _ ↦ le_rfl)

end AxialStrongFrontier

/-! ### 2. Equality $G^w = G$ and strong monotonicity of max RM -/

section StrongMonotonicity

variable {K m s : ℕ}

/-- **Equality $G^w(\bm{x}, \bm{y}) = G(\bm{x}, \bm{y})$ and attainment of max RM**:
for any $(\bm{x}, \bm{y}) \in P_{\mathrm{EXFA}} \cap \mathbb{R}^{m+s}_{++}$, there exists an
optimal solution $(\bm{\theta}^*, \bm{\phi}^*)$ of the max RM model attaining
$G(\bm{x}, \bm{y}) = G^w(\bm{x}, \bm{y})$. -/
theorem exists_isMaxRMOptimal_and_eq_weakMaxRM (hK : 0 < K) (hm : 0 < m) (hs : 0 < s)
    {V : Fin K → Fin m → ℝ} {U : Fin K → Fin s → ℝ} {psi : Fin K → ℝ}
    (hV : ∀ k i, 0 < V k i) (hU : ∀ k r, 0 < U k r)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hp : (x, y) ∈ exfaPPS V U psi)
    (hx : ∀ i, 0 < x i) (hy : ∀ r, 0 < y r) :
    ∃ theta phi, IsMaxRMOptimal (exfaPPS V U psi) x y theta phi ∧
      maxRM (exfaPPS V U psi) x y = weakMaxRM (exfaPPS V U psi) x y := by
  let Q := exfaPPS V U psi
  have hms : 0 < m + s := by omega
  let theta' := axialInputMin Q x y
  let phi' := axialOutputMax Q x y
  have hred := weakMaxRM_eq_max_axial hK hm hs hV hU hp hx hy
  have hopt_mem := axial_opt_mem_stronglyEfficientFrontier hK hm hs hV hU hp hx hy
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup'
    (⟨⟨0, hm⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin m)).Nonempty)
    fun i ↦ russellObj (fun j ↦ if j = i then theta' i else 1) (fun _ : Fin s ↦ (1 : ℝ))
  obtain ⟨r₀, -, hr₀⟩ := Finset.exists_mem_eq_sup'
    (⟨⟨0, hs⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin s)).Nonempty)
    fun r ↦ russellObj (fun _ : Fin m ↦ (1 : ℝ)) (fun q ↦ if q = r then phi' r else 1)
  have hle_weak : ∀ t p, IsMaxRMFeasible Q x y t p → russellObj t p ≤ weakMaxRM Q x y := by
    intro t p hfeas
    rw [weakMaxRM_def]
    refine le_csSup ⟨1, ?_⟩ ⟨t, p, hfeas.isWeakMaxRMFeasible hms, rfl⟩
    rintro _ ⟨t', p', hf', rfl⟩
    exact russellObj_le_one_of_bounds (fun i ↦ (hf'.1 i).2) hf'.2.1
  have hred' : weakMaxRM Q x y = max
      (russellObj (fun j ↦ if j = i₀ then theta' i₀ else 1) (fun _ : Fin s ↦ (1 : ℝ)))
      (russellObj (fun _ : Fin m ↦ (1 : ℝ)) (fun q ↦ if q = r₀ then phi' r₀ else 1)) := by
    simpa only [Q, theta', phi', hi₀, hr₀] using hred
  rcases le_total
      (russellObj (fun j ↦ if j = i₀ then theta' i₀ else 1) (fun _ : Fin s ↦ (1 : ℝ)))
      (russellObj (fun _ : Fin m ↦ (1 : ℝ)) (fun q ↦ if q = r₀ then phi' r₀ else 1))
      with hle | hge
  · have hgw : weakMaxRM Q x y =
        russellObj (fun _ : Fin m ↦ (1 : ℝ)) (fun q ↦ if q = r₀ then phi' r₀ else 1) := by
      rw [hred', max_eq_right hle]
    let theta : Fin m → ℝ := fun _ ↦ 1
    let phi : Fin s → ℝ := fun q ↦ if q = r₀ then phi' r₀ else 1
    have hfeas : IsMaxRMFeasible Q x y theta phi := by
      have hgr := (isGreatest_axialOutputMax_exfaPPS hK hU hp hy r₀).1
      refine ⟨fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun q ↦ ?_, ?_⟩
      · by_cases hq : q = r₀
        · subst hq
          simp only [phi, ↓reduceIte]
          exact hgr.1
        · simp [phi, hq]
      · have heq : (fun i ↦ theta i * x i, fun q ↦ phi q * y q) =
            (x, y + ((phi' r₀ - 1) * y r₀) • (Pi.single r₀ 1 : Fin s → ℝ)) := by
          refine Prod.ext (funext fun i ↦ ?_) (funext fun q ↦ ?_)
          · simp [theta]
          · dsimp only
            rw [add_smul_single_apply]
            by_cases hq : q = r₀
            · subst hq; simp [phi]; ring
            · simp [phi, hq]
        rw [heq]
        exact hopt_mem.2 r₀ hgw
    have hopt : IsMaxRMOptimal Q x y theta phi :=
      ⟨hfeas, fun t p hf ↦ (hle_weak t p hf).trans_eq hgw⟩
    exact ⟨theta, phi, hopt, hopt.maxRM_eq.trans hgw.symm⟩
  · have hgw : weakMaxRM Q x y =
        russellObj (fun j ↦ if j = i₀ then theta' i₀ else 1) (fun _ : Fin s ↦ (1 : ℝ)) := by
      rw [hred', max_eq_left hge]
    let theta : Fin m → ℝ := fun j ↦ if j = i₀ then theta' i₀ else 1
    let phi : Fin s → ℝ := fun _ ↦ 1
    have hfeas : IsMaxRMFeasible Q x y theta phi := by
      have hbi := axialInputMin_bounds_and_mem hK hV hp hx i₀
      refine ⟨fun j ↦ ?_, fun _ ↦ le_rfl, ?_⟩
      · by_cases hj : j = i₀
        · subst hj
          simp only [theta, ↓reduceIte]
          exact ⟨hbi.1, hbi.2.1⟩
        · simp [theta, hj]
      · have heq : (fun j ↦ theta j * x j, fun r ↦ phi r * y r) =
            (x - ((1 - theta' i₀) * x i₀) • (Pi.single i₀ 1 : Fin m → ℝ), y) := by
          refine Prod.ext (funext fun j ↦ ?_) (funext fun r ↦ ?_)
          · dsimp only
            rw [sub_smul_single_apply]
            by_cases hj : j = i₀
            · subst hj; simp [theta]; ring
            · simp [theta, hj]
          · simp [phi]
        rw [heq]
        exact (hopt_mem.1 i₀ hgw).1
    have hopt : IsMaxRMOptimal Q x y theta phi :=
      ⟨hfeas, fun t p hf ↦ (hle_weak t p hf).trans_eq hgw⟩
    exact ⟨theta, phi, hopt, hopt.maxRM_eq.trans hgw.symm⟩

/-- Identity $G^w(\bm{x}, \bm{y}) = G(\bm{x}, \bm{y})$ for any
$(\bm{x}, \bm{y}) \in P_{\mathrm{EXFA}} \cap \mathbb{R}^{m+s}_{++}$. -/
theorem weakMaxRM_eq_maxRM (hK : 0 < K) (hm : 0 < m) (hs : 0 < s)
    {V : Fin K → Fin m → ℝ} {U : Fin K → Fin s → ℝ} {psi : Fin K → ℝ}
    (hV : ∀ k i, 0 < V k i) (hU : ∀ k r, 0 < U k r)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hp : (x, y) ∈ exfaPPS V U psi)
    (hx : ∀ i, 0 < x i) (hy : ∀ r, 0 < y r) :
    weakMaxRM (exfaPPS V U psi) x y = maxRM (exfaPPS V U psi) x y :=
  (exists_isMaxRMOptimal_and_eq_weakMaxRM hK hm hs hV hU hp hx hy).choose_spec.choose_spec.2.symm

/-- Range $0 < G(\bm{x}, \bm{y}) \le 1$ of the maximum Russell graph measure on
$P_{\mathrm{EXFA}} \cap \mathbb{R}^{m+s}_{++}$. -/
theorem maxRM_pos_and_le_one (hK : 0 < K) (hm : 0 < m) (hs : 0 < s)
    {V : Fin K → Fin m → ℝ} {U : Fin K → Fin s → ℝ} {psi : Fin K → ℝ}
    (hV : ∀ k i, 0 < V k i) (hU : ∀ k r, 0 < U k r)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hp : (x, y) ∈ exfaPPS V U psi)
    (hx : ∀ i, 0 < x i) (hy : ∀ r, 0 < y r) :
    0 < maxRM (exfaPPS V U psi) x y ∧ maxRM (exfaPPS V U psi) x y ≤ 1 := by
  obtain ⟨theta, phi, hopt, _⟩ := exists_isMaxRMOptimal_and_eq_weakMaxRM hK hm hs hV hU hp hx hy
  rw [hopt.maxRM_eq]
  refine ⟨?_, russellObj_le_one_of_bounds (fun i ↦ (hopt.1.1 i).2) hopt.1.2.1⟩
  rw [russellObj_def]
  have hms_pos : (0 : ℝ) < (m : ℝ) + s := by
    have : (0 : ℝ) < s := Nat.cast_pos.mpr hs
    linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
  refine div_pos ?_ hms_pos
  have h1 : 0 ≤ ∑ i, theta i := Finset.sum_nonneg fun i _ ↦ (hopt.1.1 i).1
  have h2 : 0 < ∑ r : Fin s, (phi r)⁻¹ :=
    Finset.sum_pos (fun r _ ↦ inv_pos.mpr (lt_of_lt_of_le zero_lt_one (hopt.1.2.1 r)))
      ⟨⟨0, hs⟩, Finset.mem_univ _⟩
  linarith

/-- **Strong monotonicity of the maximum Russell graph measure $G$**: for any
$(\bm{x}^1, \bm{y}^1), (\bm{x}^2, \bm{y}^2) \in P_{\mathrm{EXFA}} \cap \mathbb{R}^{m+s}_{++}$
satisfying $(\bm{x}^1, -\bm{y}^1) \le (\bm{x}^2, -\bm{y}^2)$ and
$(\bm{x}^1, -\bm{y}^1) \ne (\bm{x}^2, -\bm{y}^2)$, we have
$G(\bm{x}^1, \bm{y}^1) > G(\bm{x}^2, \bm{y}^2)$. -/
theorem maxRM_strict_anti_of_dominates (hK : 0 < K) (hm : 0 < m) (hs : 0 < s)
    {V : Fin K → Fin m → ℝ} {U : Fin K → Fin s → ℝ} {psi : Fin K → ℝ}
    (hV : ∀ k i, 0 < V k i) (hU : ∀ k r, 0 < U k r)
    {x₁ x₂ : Fin m → ℝ} {y₁ y₂ : Fin s → ℝ}
    (hp₁ : (x₁, y₁) ∈ exfaPPS V U psi) (hp₂ : (x₂, y₂) ∈ exfaPPS V U psi)
    (hx₁ : ∀ i, 0 < x₁ i) (hy₁ : ∀ r, 0 < y₁ r)
    (hx₂ : ∀ i, 0 < x₂ i) (hy₂ : ∀ r, 0 < y₂ r)
    (hdomX : x₁ ≤ x₂) (hdomY : y₂ ≤ y₁) (hne : (x₁, y₁) ≠ (x₂, y₂)) :
    maxRM (exfaPPS V U psi) x₂ y₂ < maxRM (exfaPPS V U psi) x₁ y₁ := by
  let Q := exfaPPS V U psi
  have hms : 0 < m + s := by omega
  have hms_pos : (0 : ℝ) < (m : ℝ) + s := by exact_mod_cast hms
  rw [← weakMaxRM_eq_maxRM hK hm hs hV hU hp₁ hx₁ hy₁,
    ← weakMaxRM_eq_maxRM hK hm hs hV hU hp₂ hx₂ hy₂]
  have hred₁ := weakMaxRM_eq_max_axial hK hm hs hV hU hp₁ hx₁ hy₁
  have hred₂ := weakMaxRM_eq_max_axial hK hm hs hV hU hp₂ hx₂ hy₂
  have hopt₂ := axial_opt_mem_stronglyEfficientFrontier hK hm hs hV hU hp₂ hx₂ hy₂
  let theta'₂ := axialInputMin Q x₂ y₂
  let phi'₂ := axialOutputMax Q x₂ y₂
  obtain ⟨i₂, -, hi₂⟩ := Finset.exists_mem_eq_sup'
    (⟨⟨0, hm⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin m)).Nonempty)
    fun i ↦ russellObj (fun j ↦ if j = i then theta'₂ i else 1) (fun _ : Fin s ↦ (1 : ℝ))
  obtain ⟨r₂, -, hr₂⟩ := Finset.exists_mem_eq_sup'
    (⟨⟨0, hs⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin s)).Nonempty)
    fun r ↦ russellObj (fun _ : Fin m ↦ (1 : ℝ)) (fun q ↦ if q = r then phi'₂ r else 1)
  have hred₂' : weakMaxRM Q x₂ y₂ = max
      (russellObj (fun j ↦ if j = i₂ then theta'₂ i₂ else 1) (fun _ : Fin s ↦ (1 : ℝ)))
      (russellObj (fun _ : Fin m ↦ (1 : ℝ)) (fun q ↦ if q = r₂ then phi'₂ r₂ else 1)) := by
    simpa only [Q, theta'₂, phi'₂, hi₂, hr₂] using hred₂
  rcases le_total
      (russellObj (fun j ↦ if j = i₂ then theta'₂ i₂ else 1) (fun _ : Fin s ↦ (1 : ℝ)))
      (russellObj (fun _ : Fin m ↦ (1 : ℝ)) (fun q ↦ if q = r₂ then phi'₂ r₂ else 1))
      with hle | hge
  · have hgw₂ : weakMaxRM Q x₂ y₂ =
        russellObj (fun _ : Fin m ↦ (1 : ℝ)) (fun q ↦ if q = r₂ then phi'₂ r₂ else 1) := by
      rw [hred₂', max_eq_right hle]
    let phi₂ := axialOutputMax Q x₂ y₂ r₂
    let phi₁ := axialOutputMax Q x₁ y₁ r₂
    have hphi₂_ge1 : 1 ≤ phi₂ := (isGreatest_axialOutputMax_exfaPPS hK hU hp₂ hy₂ r₂).1.1
    have hstrong₂ : (x₂, y₂ + ((phi₂ - 1) * y₂ r₂) • Pi.single r₂ 1) ∈
        stronglyEfficientFrontier Q := hopt₂.2 r₂ hgw₂
    rw [mem_stronglyEfficientFrontier_exfaPPS_iff hK hs hV hU] at hstrong₂
    obtain ⟨l, hl_eq⟩ := hstrong₂.2
    dsimp only at hl_eq
    rw [dotProduct_add_smul_single] at hl_eq
    let w₂ := y₂ + ((phi₂ - 1) * y₂ r₂) • Pi.single r₂ 1
    let w₁ := y₁ + ((phi₂ - 1) * y₁ r₂) • Pi.single r₂ 1
    have hw_le : w₂ ≤ w₁ := by
      intro r
      simp only [w₂, w₁, add_smul_single_apply]
      by_cases hr : r = r₂
      · subst hr
        simp only [↓reduceIte]
        have h1 : y₂ r + (phi₂ - 1) * y₂ r = phi₂ * y₂ r := by ring
        have h2 : y₁ r + (phi₂ - 1) * y₁ r = phi₂ * y₁ r := by ring
        rw [h1, h2]
        exact mul_le_mul_of_nonneg_left (hdomY r) (zero_le_one.trans hphi₂_ge1)
      · simp [hr, hdomY r]
    have hstrict_hyp : psi l < -(V l ⬝ᵥ x₁) + U l ⬝ᵥ w₁ := by
      by_cases hx_eq : x₁ = x₂
      · have hy_ne : y₂ ≠ y₁ := fun h ↦ hne (Prod.ext hx_eq h.symm)
        obtain ⟨r₀, hr₀⟩ : ∃ r₀, y₂ r₀ < y₁ r₀ := by
          by_contra hnot
          push Not at hnot
          exact hy_ne (funext fun r ↦ le_antisymm (hdomY r) (hnot r))
        have hw_lt : w₂ r₀ < w₁ r₀ := by
          simp only [w₂, w₁, add_smul_single_apply]
          by_cases hr : r₀ = r₂
          · subst hr
            simp only [↓reduceIte]
            have h1 : y₂ r₀ + (phi₂ - 1) * y₂ r₀ = phi₂ * y₂ r₀ := by ring
            have h2 : y₁ r₀ + (phi₂ - 1) * y₁ r₀ = phi₂ * y₁ r₀ := by ring
            rw [h1, h2]
            exact mul_lt_mul_of_pos_left hr₀ (lt_of_lt_of_le zero_lt_one hphi₂_ge1)
          · simp [hr, hr₀]
        have hUy_lt : U l ⬝ᵥ w₂ < U l ⬝ᵥ w₁ :=
          Finset.sum_lt_sum (fun r _ ↦ mul_le_mul_of_nonneg_left (hw_le r) (hU l r).le)
            ⟨r₀, Finset.mem_univ r₀, mul_lt_mul_of_pos_left hw_lt (hU l r₀)⟩
        rw [dotProduct_add_smul_single] at hUy_lt
        rw [hx_eq]
        linarith
      · obtain ⟨i₀, hi₀⟩ : ∃ i₀, x₁ i₀ < x₂ i₀ := by
          by_contra hnot
          push Not at hnot
          exact hx_eq (funext fun i ↦ le_antisymm (hdomX i) (hnot i))
        have hVx_lt : V l ⬝ᵥ x₁ < V l ⬝ᵥ x₂ :=
          Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hdomX i) (hV l i).le)
            ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left hi₀ (hV l i₀)⟩
        have hUy_le : U l ⬝ᵥ w₂ ≤ U l ⬝ᵥ w₁ :=
          Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hw_le r) (hU l r).le
        rw [dotProduct_add_smul_single, dotProduct_add_smul_single] at hUy_le
        rw [dotProduct_add_smul_single]
        linarith
    have hphi₁_lt : phi₁ < phi₂ := by
      by_contra hle_phi
      push Not at hle_phi
      have hmem₁ := (isGreatest_axialOutputMax_exfaPPS hK hU hp₁ hy₁ r₂).1.2.2.2 l
      dsimp only at hmem₁
      rw [dotProduct_add_smul_single] at hmem₁
      have hmul : (phi₂ - 1) * y₁ r₂ * U l r₂ ≤ (phi₁ - 1) * y₁ r₂ * U l r₂ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (hy₁ r₂).le)
          (hU l r₂).le
      rw [dotProduct_add_smul_single] at hstrict_hyp
      linarith
    have hphi₁_ge1 : 1 ≤ phi₁ := (isGreatest_axialOutputMax_exfaPPS hK hU hp₁ hy₁ r₂).1.1
    have hinv_lt : phi₂⁻¹ < phi₁⁻¹ :=
      inv_strictAnti₀ (lt_of_lt_of_le zero_lt_one hphi₁_ge1) hphi₁_lt
    have hobj_lt :
        russellObj (fun _ : Fin m ↦ (1 : ℝ)) (fun q ↦ if q = r₂ then phi₂ else 1) <
        russellObj (fun _ : Fin m ↦ (1 : ℝ)) (fun q ↦ if q = r₂ then phi₁ else 1) := by
      rw [russellObj_axial_output_eq hms, russellObj_axial_output_eq hms]
      exact div_lt_div_of_pos_right (by linarith) hms_pos
    have hle_gw₁ :
        russellObj (fun _ : Fin m ↦ (1 : ℝ)) (fun q ↦ if q = r₂ then phi₁ else 1) ≤
          weakMaxRM Q x₁ y₁ := by
      rw [hred₁]
      exact (Finset.le_sup' (fun r ↦ russellObj (fun _ : Fin m ↦ (1 : ℝ))
          (fun q ↦ if q = r then axialOutputMax Q x₁ y₁ r else 1))
        (Finset.mem_univ r₂)).trans (le_max_right _ _)
    exact (hgw₂ ▸ hobj_lt).trans_le hle_gw₁
  · have hgw₂ : weakMaxRM Q x₂ y₂ =
        russellObj (fun j ↦ if j = i₂ then theta'₂ i₂ else 1) (fun _ : Fin s ↦ (1 : ℝ)) := by
      rw [hred₂', max_eq_left hge]
    let theta₂ := axialInputMin Q x₂ y₂ i₂
    let theta₁ := axialInputMin Q x₁ y₁ i₂
    obtain ⟨hstrong₂, htheta₂_pos⟩ := hopt₂.1 i₂ hgw₂
    have htheta₂_pos' : 0 < theta₂ := htheta₂_pos
    rw [mem_stronglyEfficientFrontier_exfaPPS_iff hK hs hV hU] at hstrong₂
    obtain ⟨l, hl_eq⟩ := hstrong₂.2
    dsimp only at hl_eq
    rw [dotProduct_sub_smul_single] at hl_eq
    have hl_eq' : -(V l ⬝ᵥ x₂ - (1 - theta₂) * x₂ i₂ * V l i₂) + U l ⬝ᵥ y₂ = psi l := hl_eq
    let z₂ := x₂ - ((1 - theta₂) * x₂ i₂) • (Pi.single i₂ 1 : Fin m → ℝ)
    let z₁ := x₁ - ((1 - theta₂) * x₁ i₂) • (Pi.single i₂ 1 : Fin m → ℝ)
    have hz_le : z₁ ≤ z₂ := by
      intro i
      simp only [z₁, z₂, sub_smul_single_apply]
      by_cases hi : i = i₂
      · subst hi
        simp only [↓reduceIte]
        have h1 : x₁ i - (1 - theta₂) * x₁ i = theta₂ * x₁ i := by ring
        have h2 : x₂ i - (1 - theta₂) * x₂ i = theta₂ * x₂ i := by ring
        rw [h1, h2]
        exact mul_le_mul_of_nonneg_left (hdomX i) htheta₂_pos'.le
      · simp [hi, hdomX i]
    have hstrict_hyp : psi l < -(V l ⬝ᵥ x₁ - (1 - theta₂) * x₁ i₂ * V l i₂) + U l ⬝ᵥ y₁ := by
      by_cases hy_eq : y₁ = y₂
      · have hx_ne : x₁ ≠ x₂ := fun h ↦ hne (Prod.ext h hy_eq)
        obtain ⟨i₀, hi₀⟩ : ∃ i₀, x₁ i₀ < x₂ i₀ := by
          by_contra hnot
          push Not at hnot
          exact hx_ne (funext fun i ↦ le_antisymm (hdomX i) (hnot i))
        have hz_lt : z₁ i₀ < z₂ i₀ := by
          simp only [z₁, z₂, sub_smul_single_apply]
          by_cases hi : i₀ = i₂
          · subst hi
            simp only [↓reduceIte]
            have h1 : x₁ i₀ - (1 - theta₂) * x₁ i₀ = theta₂ * x₁ i₀ := by ring
            have h2 : x₂ i₀ - (1 - theta₂) * x₂ i₀ = theta₂ * x₂ i₀ := by ring
            rw [h1, h2]
            exact mul_lt_mul_of_pos_left hi₀ htheta₂_pos'
          · simp [hi, hi₀]
        have hVx_lt : V l ⬝ᵥ z₁ < V l ⬝ᵥ z₂ :=
          Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hz_le i) (hV l i).le)
            ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left hz_lt (hV l i₀)⟩
        rw [dotProduct_sub_smul_single, dotProduct_sub_smul_single] at hVx_lt
        rw [hy_eq]
        linarith
      · obtain ⟨r₀, hr₀⟩ : ∃ r₀, y₂ r₀ < y₁ r₀ := by
          by_contra hnot
          push Not at hnot
          exact hy_eq (funext fun r ↦ le_antisymm (hnot r) (hdomY r))
        have hVx_le : V l ⬝ᵥ z₁ ≤ V l ⬝ᵥ z₂ :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hz_le i) (hV l i).le
        have hUy_lt : U l ⬝ᵥ y₂ < U l ⬝ᵥ y₁ :=
          Finset.sum_lt_sum (fun r _ ↦ mul_le_mul_of_nonneg_left (hdomY r) (hU l r).le)
            ⟨r₀, Finset.mem_univ r₀, mul_lt_mul_of_pos_left hr₀ (hU l r₀)⟩
        rw [dotProduct_sub_smul_single, dotProduct_sub_smul_single] at hVx_le
        linarith
    have htheta₂_lt : theta₂ < theta₁ := by
      by_contra hle_theta
      push Not at hle_theta
      have hle_theta' : theta₁ ≤ theta₂ := hle_theta
      have hmem₁ := (axialInputMin_bounds_and_mem hK hV hp₁ hx₁ i₂).2.2.2.2 l
      rw [dotProduct_sub_smul_single] at hmem₁
      have hmem₁' : -(V l ⬝ᵥ x₁ - (1 - theta₁) * x₁ i₂ * V l i₂) + U l ⬝ᵥ y₁ ≤ psi l := hmem₁
      have hmul : (1 - theta₂) * x₁ i₂ * V l i₂ ≤ (1 - theta₁) * x₁ i₂ * V l i₂ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (hx₁ i₂).le)
          (hV l i₂).le
      linarith
    have hobj_lt :
        russellObj (fun j ↦ if j = i₂ then theta₂ else 1) (fun _ : Fin s ↦ (1 : ℝ)) <
        russellObj (fun j ↦ if j = i₂ then theta₁ else 1) (fun _ : Fin s ↦ (1 : ℝ)) := by
      rw [russellObj_axial_input_eq hms, russellObj_axial_input_eq hms]
      exact div_lt_div_of_pos_right (by linarith) hms_pos
    have hle_gw₁ : russellObj (fun j ↦ if j = i₂ then theta₁ else 1) (fun _ : Fin s ↦ (1 : ℝ)) ≤
        weakMaxRM Q x₁ y₁ := by
      rw [hred₁]
      exact (Finset.le_sup' (fun i ↦
        russellObj (fun j ↦ if j = i then axialInputMin Q x₁ y₁ i else 1) (fun _ : Fin s ↦ (1 : ℝ)))
        (Finset.mem_univ i₂)).trans (le_max_left _ _)
    exact (hgw₂ ▸ hobj_lt).trans_le hle_gw₁

end StrongMonotonicity

/-! ### 3. Commensurable Hölder distance representation and closest-target property -/

section HolderDistanceAndClosestTarget

variable {K m s : ℕ}

/-- The commensurable Hölder input distance function $D^-(\bm{x}, \bm{y})$ relative to
$\partial^w(Q)$:
$$D^-(\bm{x}, \bm{y}) := \min\left\{ \sum_{i=1}^m (1 - \theta_i) \;\middle|\;
\left(\sum_{i=1}^m \theta_i x_i \bm{e}_i, \bm{y}\right) \in \partial^w(Q),\;
\bm{0} \le \bm{\theta} \le \bm{e} \right\}.$$ -/
noncomputable def holderInputDist (Q : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (x : Fin m → ℝ) (y : Fin s → ℝ) : ℝ :=
  sInf {d : ℝ | ∃ theta : Fin m → ℝ, (∀ i, 0 ≤ theta i ∧ theta i ≤ 1) ∧
    (fun i ↦ theta i * x i, y) ∈ weaklyEfficientFrontier Q ∧ d = ∑ i, (1 - theta i)}

/-- Definitional equality for `holderInputDist`. -/
lemma holderInputDist_def (Q : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (x : Fin m → ℝ) (y : Fin s → ℝ) :
    holderInputDist Q x y =
      sInf {d : ℝ | ∃ theta : Fin m → ℝ, (∀ i, 0 ≤ theta i ∧ theta i ≤ 1) ∧
        (fun i ↦ theta i * x i, y) ∈ weaklyEfficientFrontier Q ∧ d = ∑ i, (1 - theta i)} :=
  rfl

/-- The commensurable Hölder output distance function $D^+(\bm{x}, \bm{y})$ relative to
$\partial^w(Q)$:
$$D^+(\bm{x}, \bm{y}) := \min\left\{ \sum_{r=1}^s (\phi_r - 1) \;\middle|\;
\left(\bm{x}, \sum_{r=1}^s \phi_r y_r \bm{e}_r\right) \in \partial^w(Q),\;
\bm{e} \le \bm{\phi} \right\}.$$ -/
noncomputable def holderOutputDist (Q : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (x : Fin m → ℝ) (y : Fin s → ℝ) : ℝ :=
  sInf {d : ℝ | ∃ phi : Fin s → ℝ, (∀ r, 1 ≤ phi r) ∧
    (x, fun r ↦ phi r * y r) ∈ weaklyEfficientFrontier Q ∧ d = ∑ r, (phi r - 1)}

/-- Definitional equality for `holderOutputDist`. -/
lemma holderOutputDist_def (Q : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (x : Fin m → ℝ) (y : Fin s → ℝ) :
    holderOutputDist Q x y =
      sInf {d : ℝ | ∃ phi : Fin s → ℝ, (∀ r, 1 ≤ phi r) ∧
        (x, fun r ↦ phi r * y r) ∈ weaklyEfficientFrontier Q ∧ d = ∑ r, (phi r - 1)} :=
  rfl

/-- On `exfaPPS V U psi` with $(\bm{x}, \bm{y}) \in P_{\mathrm{EXFA}} \cap \mathbb{R}^{m+s}_{++}$,
the bounded axial contraction ratio `axialInputMin` equals the unconstrained infimum
$\min\{\theta \mid (\bm{x} - (1-\theta)x_i\bm{e}_i, \bm{y}) \in P_{\mathrm{EXFA}}\}$. -/
lemma axialInputMin_eq_sInf_unbounded (hK : 0 < K)
    {V : Fin K → Fin m → ℝ} {U : Fin K → Fin s → ℝ} {psi : Fin K → ℝ}
    (hV : ∀ k i, 0 < V k i) {x : Fin m → ℝ} {y : Fin s → ℝ}
    (hp : (x, y) ∈ exfaPPS V U psi) (hx : ∀ i, 0 < x i) (i : Fin m) :
    axialInputMin (exfaPPS V U psi) x y i =
      sInf {t : ℝ | (x - ((1 - t) * x i) • Pi.single i 1, y) ∈ exfaPPS V U psi} := by
  let Q := exfaPPS V U psi
  have hleast := isLeast_axialInputMin_exfaPPS hK hV hp hx i
  have hunb : IsLeast {t : ℝ | (x - ((1 - t) * x i) • Pi.single i 1, y) ∈ Q}
      (axialInputMin Q x y i) := by
    refine ⟨hleast.1.2.2, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := by
      have hcoord : 0 ≤ (x - ((1 - t) * x i) • (Pi.single i 1 : Fin m → ℝ)) i := ht.1 i
      rw [sub_smul_single_apply] at hcoord
      simp only [↓reduceIte] at hcoord
      have hmul : 0 ≤ t * x i := by linarith
      exact nonneg_of_mul_nonneg_left hmul (hx i)
    rcases le_total t 1 with ht1 | h1t
    · exact hleast.2 ⟨ht0, ht1, ht⟩
    · exact hleast.1.2.1.trans h1t
  exact hunb.csInf_eq.symm

/-- On `exfaPPS V U psi` with $(\bm{x}, \bm{y}) \in P_{\mathrm{EXFA}} \cap \mathbb{R}^{m+s}_{++}$,
the bounded axial expansion ratio `axialOutputMax` equals the unconstrained supremum
$\max\{\phi \mid (\bm{x}, \bm{y} + (\phi-1)y_r\bm{e}_r) \in P_{\mathrm{EXFA}}\}$. -/
lemma axialOutputMax_eq_sSup_unbounded (hK : 0 < K)
    {V : Fin K → Fin m → ℝ} {U : Fin K → Fin s → ℝ} {psi : Fin K → ℝ}
    (hU : ∀ k r, 0 < U k r) {x : Fin m → ℝ} {y : Fin s → ℝ}
    (hp : (x, y) ∈ exfaPPS V U psi) (hy : ∀ r, 0 < y r) (r : Fin s) :
    axialOutputMax (exfaPPS V U psi) x y r =
      sSup {p : ℝ | (x, y + ((p - 1) * y r) • Pi.single r 1) ∈ exfaPPS V U psi} := by
  let Q := exfaPPS V U psi
  have hgreat := isGreatest_axialOutputMax_exfaPPS hK hU hp hy r
  have hunb : IsGreatest {p : ℝ | (x, y + ((p - 1) * y r) • Pi.single r 1) ∈ Q}
      (axialOutputMax Q x y r) := by
    refine ⟨hgreat.1.2, fun p hp' ↦ ?_⟩
    rcases le_total 1 p with h1p | hp1
    · exact hgreat.2 ⟨h1p, hp'⟩
    · exact hp1.trans hgreat.1.1
  exact hunb.csSup_eq.symm

private lemma axial_input_sum_ge_min (hK : 0 < K) (hm : 0 < m) (hs : 0 < s)
    {V : Fin K → Fin m → ℝ} {U : Fin K → Fin s → ℝ} {psi : Fin K → ℝ}
    (hV : ∀ k i, 0 < V k i) (hU : ∀ k r, 0 < U k r)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hp : (x, y) ∈ exfaPPS V U psi)
    (hx : ∀ i, 0 < x i) (hy : ∀ r, 0 < y r)
    {theta : Fin m → ℝ} (htheta : ∀ i, 0 ≤ theta i ∧ theta i ≤ 1)
    (hmem : (fun i ↦ theta i * x i, y) ∈ weaklyEfficientFrontier (exfaPPS V U psi)) :
    let Q := exfaPPS V U psi
    let dM : Fin m → ℝ := fun i ↦ 1 - axialInputMin Q x y i
    Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ dM ≤ ∑ i, (1 - theta i) := by
  intro Q dM
  let dmin := Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ dM
  by_cases hstrong : (x, y) ∈ stronglyEfficientFrontier Q
  · have htheta1 : ∀ i, theta i = 1 := by
      intro i
      by_contra hne1
      have hlt1 : theta i < 1 := lt_of_le_of_ne (htheta i).2 hne1
      have hne_pair : (fun j ↦ theta j * x j, y) ≠ (x, y) := by
        intro heq
        have hci := congrArg (fun q : (Fin m → ℝ) × (Fin s → ℝ) ↦ q.1 i) heq
        simp only at hci
        have h1 : theta i * x i < 1 * x i := mul_lt_mul_of_pos_right hlt1 (hx i)
        linarith
      exact hstrong.2 _ hne_pair
        (fun j ↦ mul_le_of_le_one_left (hx j).le (htheta j).2) le_rfl hmem.1
    have hsum0 : ∑ i, (1 - theta i) = 0 := by simp [htheta1]
    let i₀ : Fin m := ⟨0, hm⟩
    have hbi := axialInputMin_bounds_and_mem hK hV hp hx i₀
    have ht01 : axialInputMin Q x y i₀ = 1 := by
      by_contra hne1
      have hlt1 : axialInputMin Q x y i₀ < 1 := lt_of_le_of_ne hbi.2.1 hne1
      have hne_pair :
          (x - ((1 - axialInputMin Q x y i₀) * x i₀) • Pi.single i₀ 1, y) ≠ (x, y) := by
        intro heq
        have hci := congrArg (fun q : (Fin m → ℝ) × (Fin s → ℝ) ↦ q.1 i₀) heq
        dsimp only at hci
        rw [sub_smul_single_apply] at hci
        simp only [↓reduceIte] at hci
        have hpos : 0 < (1 - axialInputMin Q x y i₀) * x i₀ :=
          mul_pos (sub_pos.mpr hlt1) (hx i₀)
        linarith
      have hx_le :
          x - ((1 - axialInputMin Q x y i₀) * x i₀) • Pi.single i₀ 1 ≤ x := by
        intro j
        rw [sub_smul_single_apply]
        by_cases hj : j = i₀
        · subst hj
          have h1 : x i₀ - (1 - axialInputMin Q x y i₀) * x i₀ = axialInputMin Q x y i₀ * x i₀ := by
            ring
          rw [h1]
          exact mul_le_of_le_one_left (hx i₀).le hbi.2.1
        · simp [hj]
      exact hstrong.2 _ hne_pair hx_le le_rfl hbi.2.2
    have hle : dmin ≤ dM i₀ := Finset.inf'_le dM (Finset.mem_univ i₀)
    dsimp only [dM] at hle
    linarith
  · obtain ⟨hdM_pos, hdP_pos⟩ :=
      axial_pos_of_not_mem_stronglyEfficientFrontier hK hs hV hU hp hx hy hstrong
    have hfeas : IsWeakMaxRMFeasible Q x y theta (fun _ ↦ 1) := by
      refine ⟨htheta, fun _ ↦ le_rfl, ?_⟩
      simpa only [one_mul] using hmem
    have hS1 := axial_scaling_factor_ge_one hK hm hs hV hU hp hx hy hfeas hdM_pos hdP_pos
    simp only [sub_self, zero_div, Finset.sum_const_zero, add_zero] at hS1
    have hdmin_pos : 0 < dmin := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hdM_pos i
    have hdiv_le : ∑ i, (1 - theta i) / dM i ≤ (∑ i, (1 - theta i)) / dmin := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr (htheta i).2) hdmin_pos
        (Finset.inf'_le dM (Finset.mem_univ i))
    exact (one_le_div hdmin_pos).mp (hS1.trans hdiv_le)

private lemma axial_output_sum_ge_min (hK : 0 < K) (hm : 0 < m) (hs : 0 < s)
    {V : Fin K → Fin m → ℝ} {U : Fin K → Fin s → ℝ} {psi : Fin K → ℝ}
    (hV : ∀ k i, 0 < V k i) (hU : ∀ k r, 0 < U k r)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hp : (x, y) ∈ exfaPPS V U psi)
    (hx : ∀ i, 0 < x i) (hy : ∀ r, 0 < y r)
    {phi : Fin s → ℝ} (hphi : ∀ r, 1 ≤ phi r)
    (hmem : (x, fun r ↦ phi r * y r) ∈ weaklyEfficientFrontier (exfaPPS V U psi)) :
    let Q := exfaPPS V U psi
    let dP : Fin s → ℝ := fun r ↦ axialOutputMax Q x y r - 1
    Finset.univ.inf' ⟨⟨0, hs⟩, Finset.mem_univ _⟩ dP ≤ ∑ r, (phi r - 1) := by
  intro Q dP
  let dmin := Finset.univ.inf' ⟨⟨0, hs⟩, Finset.mem_univ _⟩ dP
  by_cases hstrong : (x, y) ∈ stronglyEfficientFrontier Q
  · have hphi1 : ∀ r, phi r = 1 := by
      intro r
      by_contra hne1
      have hgt1 : 1 < phi r := lt_of_le_of_ne (hphi r) (Ne.symm hne1)
      have hne_pair : (x, fun q ↦ phi q * y q) ≠ (x, y) := by
        intro heq
        have hcr := congrArg (fun q : (Fin m → ℝ) × (Fin s → ℝ) ↦ q.2 r) heq
        simp only at hcr
        have h1 : 1 * y r < phi r * y r := mul_lt_mul_of_pos_right hgt1 (hy r)
        linarith
      exact hstrong.2 _ hne_pair le_rfl
        (fun q ↦ le_mul_of_one_le_left (hy q).le (hphi q)) hmem.1
    have hsum0 : ∑ r, (phi r - 1) = 0 := by simp [hphi1]
    let r₀ : Fin s := ⟨0, hs⟩
    have hgr := (isGreatest_axialOutputMax_exfaPPS hK hU hp hy r₀).1
    have hp01 : axialOutputMax Q x y r₀ = 1 := by
      by_contra hne1
      have hgt1 : 1 < axialOutputMax Q x y r₀ := lt_of_le_of_ne hgr.1 (Ne.symm hne1)
      have hne_pair :
          (x, y + ((axialOutputMax Q x y r₀ - 1) * y r₀) • Pi.single r₀ 1) ≠ (x, y) := by
        intro heq
        have hcr := congrArg (fun q : (Fin m → ℝ) × (Fin s → ℝ) ↦ q.2 r₀) heq
        dsimp only at hcr
        rw [add_smul_single_apply] at hcr
        simp only [↓reduceIte] at hcr
        have hpos : 0 < (axialOutputMax Q x y r₀ - 1) * y r₀ :=
          mul_pos (sub_pos.mpr hgt1) (hy r₀)
        linarith
      have hy_le :
          y ≤ y + ((axialOutputMax Q x y r₀ - 1) * y r₀) • Pi.single r₀ 1 := by
        intro q
        rw [add_smul_single_apply]
        by_cases hq : q = r₀
        · subst hq
          have h1 :
              y r₀ + (axialOutputMax Q x y r₀ - 1) * y r₀ = axialOutputMax Q x y r₀ * y r₀ := by
            ring
          rw [h1]
          exact le_mul_of_one_le_left (hy r₀).le hgr.1
        · simp [hq]
      exact hstrong.2 _ hne_pair le_rfl hy_le hgr.2
    have hle : dmin ≤ dP r₀ := Finset.inf'_le dP (Finset.mem_univ r₀)
    dsimp only [dP] at hle
    linarith
  · obtain ⟨hdM_pos, hdP_pos⟩ :=
      axial_pos_of_not_mem_stronglyEfficientFrontier hK hs hV hU hp hx hy hstrong
    have hfeas : IsWeakMaxRMFeasible Q x y (fun _ ↦ 1) phi := by
      refine ⟨fun _ ↦ ⟨zero_le_one, le_rfl⟩, hphi, ?_⟩
      simpa only [one_mul] using hmem
    have hS1 := axial_scaling_factor_ge_one hK hm hs hV hU hp hx hy hfeas hdM_pos hdP_pos
    simp only [sub_self, zero_div, Finset.sum_const_zero, zero_add] at hS1
    have hdmin_pos : 0 < dmin := (Finset.lt_inf'_iff _).mpr fun r _ ↦ hdP_pos r
    have hdiv_le : ∑ r, (phi r - 1) / dP r ≤ (∑ r, (phi r - 1)) / dmin := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr (hphi r)) hdmin_pos
        (Finset.inf'_le dP (Finset.mem_univ r))
    exact (one_le_div hdmin_pos).mp (hS1.trans hdiv_le)

/-- **Axial characterization of $D^-$**: for any
$(\bm{x}, \bm{y}) \in P_{\mathrm{EXFA}} \cap \mathbb{R}^{m+s}_{++}$,
$$D^-(\bm{x}, \bm{y}) = 1 - \max_{i=1,\dots,m} \theta'_i = \min_{i=1,\dots,m} (1 - \theta'_i).$$ -/
theorem holderInputDist_eq_one_sub_max (hK : 0 < K) (hm : 0 < m) (hs : 0 < s)
    {V : Fin K → Fin m → ℝ} {U : Fin K → Fin s → ℝ} {psi : Fin K → ℝ}
    (hV : ∀ k i, 0 < V k i) (hU : ∀ k r, 0 < U k r)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hp : (x, y) ∈ exfaPPS V U psi)
    (hx : ∀ i, 0 < x i) (hy : ∀ r, 0 < y r) :
    let Q := exfaPPS V U psi
    let theta' := axialInputMin Q x y
    holderInputDist Q x y = 1 - Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ theta' := by
  intro Q theta'
  let dM : Fin m → ℝ := fun i ↦ 1 - theta' i
  let dmin := Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ dM
  have hleast : IsLeast {d : ℝ | ∃ theta : Fin m → ℝ, (∀ i, 0 ≤ theta i ∧ theta i ≤ 1) ∧
      (fun i ↦ theta i * x i, y) ∈ weaklyEfficientFrontier Q ∧ d = ∑ i, (1 - theta i)} dmin := by
    refine ⟨?_, ?_⟩
    · obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_inf'
        (⟨⟨0, hm⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin m)).Nonempty) dM
      let theta₀ : Fin m → ℝ := fun j ↦ if j = i₀ then theta' i₀ else 1
      have hbi := axialInputMin_bounds_and_mem hK hV hp hx i₀
      refine ⟨theta₀, fun j ↦ ?_, ?_, ?_⟩
      · by_cases hj : j = i₀
        · simp only [theta₀, hj, ↓reduceIte]
          exact ⟨hbi.1, hbi.2.1⟩
        · simp [theta₀, hj]
      · have heq : (fun j ↦ theta₀ j * x j, y) =
            (x - ((1 - theta' i₀) * x i₀) • (Pi.single i₀ 1 : Fin m → ℝ), y) := by
          refine Prod.ext (funext fun j ↦ ?_) rfl
          dsimp only
          rw [sub_smul_single_apply]
          by_cases hj : j = i₀
          · subst hj; simp [theta₀]; ring
          · simp [theta₀, hj]
        rw [heq]
        exact axialInputMin_mem_weaklyEfficientFrontier hK hm hs hV hU hp hx i₀
      · have hsum : ∑ j : Fin m, (1 - theta₀ j) = dM i₀ := by
          have heq : (∑ j : Fin m, (1 - theta₀ j)) =
              ∑ j : Fin m, if j = i₀ then dM i₀ else 0 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hj : j = i₀
            · subst hj; simp [theta₀, dM]
            · simp [theta₀, hj]
          rw [heq, Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte]
        exact (hsum.trans hi₀.symm).symm
    · rintro _ ⟨theta, htheta, hmem, rfl⟩
      exact axial_input_sum_ge_min hK hm hs hV hU hp hx hy htheta hmem
  rw [holderInputDist_def, hleast.csInf_eq]
  refine le_antisymm ?_ ?_
  · obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup'
      (⟨⟨0, hm⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin m)).Nonempty) theta'
    have hle : dmin ≤ dM i₀ := Finset.inf'_le dM (Finset.mem_univ i₀)
    dsimp only [dM] at hle
    linarith
  · refine Finset.le_inf' _ _ fun i _ ↦ ?_
    exact sub_le_sub_left (Finset.le_sup' theta' (Finset.mem_univ i)) 1

/-- **Axial characterization of $D^+$**: for any
$(\bm{x}, \bm{y}) \in P_{\mathrm{EXFA}} \cap \mathbb{R}^{m+s}_{++}$,
$$D^+(\bm{x}, \bm{y}) = \min_{r=1,\dots,s} \phi'_r - 1 = \min_{r=1,\dots,s} (\phi'_r - 1).$$ -/
theorem holderOutputDist_eq_min_sub_one (hK : 0 < K) (hm : 0 < m) (hs : 0 < s)
    {V : Fin K → Fin m → ℝ} {U : Fin K → Fin s → ℝ} {psi : Fin K → ℝ}
    (hV : ∀ k i, 0 < V k i) (hU : ∀ k r, 0 < U k r)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hp : (x, y) ∈ exfaPPS V U psi)
    (hx : ∀ i, 0 < x i) (hy : ∀ r, 0 < y r) :
    let Q := exfaPPS V U psi
    let phi' := axialOutputMax Q x y
    holderOutputDist Q x y = Finset.univ.inf' ⟨⟨0, hs⟩, Finset.mem_univ _⟩ phi' - 1 := by
  intro Q phi'
  let dP : Fin s → ℝ := fun r ↦ phi' r - 1
  let dmin := Finset.univ.inf' ⟨⟨0, hs⟩, Finset.mem_univ _⟩ dP
  have hleast : IsLeast {d : ℝ | ∃ phi : Fin s → ℝ, (∀ r, 1 ≤ phi r) ∧
      (x, fun r ↦ phi r * y r) ∈ weaklyEfficientFrontier Q ∧ d = ∑ r, (phi r - 1)} dmin := by
    refine ⟨?_, ?_⟩
    · obtain ⟨r₀, -, hr₀⟩ := Finset.exists_mem_eq_inf'
        (⟨⟨0, hs⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin s)).Nonempty) dP
      let phi₀ : Fin s → ℝ := fun q ↦ if q = r₀ then phi' r₀ else 1
      have hgr := (isGreatest_axialOutputMax_exfaPPS hK hU hp hy r₀).1
      refine ⟨phi₀, fun q ↦ ?_, ?_, ?_⟩
      · by_cases hq : q = r₀
        · simp only [phi₀, hq, ↓reduceIte]
          exact hgr.1
        · simp [phi₀, hq]
      · have heq : (x, fun q ↦ phi₀ q * y q) =
            (x, y + ((phi' r₀ - 1) * y r₀) • (Pi.single r₀ 1 : Fin s → ℝ)) := by
          refine Prod.ext rfl (funext fun q ↦ ?_)
          dsimp only
          rw [add_smul_single_apply]
          by_cases hq : q = r₀
          · subst hq; simp [phi₀]; ring
          · simp [phi₀, hq]
        rw [heq]
        exact stronglyEfficientFrontier_subset_weaklyEfficientFrontier (by omega) Q
          (axialOutputMax_mem_stronglyEfficientFrontier hK hs hV hU hp hy r₀)
      · have hsum : ∑ q : Fin s, (phi₀ q - 1) = dP r₀ := by
          have heq : (∑ q : Fin s, (phi₀ q - 1)) =
              ∑ q : Fin s, if q = r₀ then dP r₀ else 0 := by
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            by_cases hq : q = r₀
            · subst hq; simp [phi₀, dP]
            · simp [phi₀, hq]
          rw [heq, Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte]
        exact (hsum.trans hr₀.symm).symm
    · rintro _ ⟨phi, hphi, hmem, rfl⟩
      exact axial_output_sum_ge_min hK hm hs hV hU hp hx hy hphi hmem
  rw [holderOutputDist_def, hleast.csInf_eq]
  refine le_antisymm ?_ ?_
  · obtain ⟨r₀, -, hr₀⟩ := Finset.exists_mem_eq_inf'
      (⟨⟨0, hs⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin s)).Nonempty) phi'
    have hle : dmin ≤ dP r₀ := Finset.inf'_le dP (Finset.mem_univ r₀)
    dsimp only [dP] at hle
    linarith
  · refine Finset.le_inf' _ _ fun r _ ↦ ?_
    exact sub_le_sub_right (Finset.inf'_le phi' (Finset.mem_univ r)) 1

/-- Nonnegativity of `holderOutputDist` on `exfaPPS V U psi`. -/
lemma holderOutputDist_nonneg (hK : 0 < K) (hm : 0 < m) (hs : 0 < s)
    {V : Fin K → Fin m → ℝ} {U : Fin K → Fin s → ℝ} {psi : Fin K → ℝ}
    (hV : ∀ k i, 0 < V k i) (hU : ∀ k r, 0 < U k r)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hp : (x, y) ∈ exfaPPS V U psi)
    (hx : ∀ i, 0 < x i) (hy : ∀ r, 0 < y r) :
    0 ≤ holderOutputDist (exfaPPS V U psi) x y := by
  rw [holderOutputDist_eq_min_sub_one hK hm hs hV hU hp hx hy]
  have h1 : 1 ≤ Finset.univ.inf' ⟨⟨0, hs⟩, Finset.mem_univ _⟩
      (axialOutputMax (exfaPPS V U psi) x y) :=
    Finset.le_inf' _ _ fun r _ ↦ (isGreatest_axialOutputMax_exfaPPS hK hU hp hy r).1.1
  linarith

/-- **Commensurable Hölder distance formula for max RM**: for any
$(\bm{x}, \bm{y}) \in P_{\mathrm{EXFA}} \cap \mathbb{R}^{m+s}_{++}$,
$$G(\bm{x}, \bm{y}) = \frac{1}{m+s} \max\left\{ m + s - D^-(\bm{x}, \bm{y}),\;
m + s - \frac{D^+(\bm{x}, \bm{y})}{1 + D^+(\bm{x}, \bm{y})} \right\}.$$ -/
theorem maxRM_eq_holderDist_formula (hK : 0 < K) (hm : 0 < m) (hs : 0 < s)
    {V : Fin K → Fin m → ℝ} {U : Fin K → Fin s → ℝ} {psi : Fin K → ℝ}
    (hV : ∀ k i, 0 < V k i) (hU : ∀ k r, 0 < U k r)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hp : (x, y) ∈ exfaPPS V U psi)
    (hx : ∀ i, 0 < x i) (hy : ∀ r, 0 < y r) :
    let Q := exfaPPS V U psi
    maxRM Q x y =
      max ((m : ℝ) + s - holderInputDist Q x y)
        ((m : ℝ) + s - holderOutputDist Q x y / (1 + holderOutputDist Q x y)) /
      ((m : ℝ) + s) := by
  intro Q
  have hms : 0 < m + s := by omega
  have hms_pos : (0 : ℝ) < (m : ℝ) + s := by exact_mod_cast hms
  let theta' := axialInputMin Q x y
  let phi' := axialOutputMax Q x y
  let dM : Fin m → ℝ := fun i ↦ 1 - theta' i
  let dP : Fin s → ℝ := fun r ↦ phi' r - 1
  have hDm_eq : holderInputDist Q x y = 1 - Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ theta' :=
    holderInputDist_eq_one_sub_max hK hm hs hV hU hp hx hy
  have hDp_eq :
      holderOutputDist Q x y = Finset.univ.inf' ⟨⟨0, hs⟩, Finset.mem_univ _⟩ phi' - 1 :=
    holderOutputDist_eq_min_sub_one hK hm hs hV hU hp hx hy
  have hDp_nonneg : 0 ≤ holderOutputDist Q x y :=
    holderOutputDist_nonneg hK hm hs hV hU hp hx hy
  have h1Dp_pos : 0 < 1 + holderOutputDist Q x y := by linarith
  have hA_eq :
      (Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun i ↦
        russellObj (fun j ↦ if j = i then theta' i else 1) (fun _ : Fin s ↦ (1 : ℝ))) =
      ((m : ℝ) + s - holderInputDist Q x y) / ((m : ℝ) + s) := by
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · rw [russellObj_axial_input_eq hms]
      refine div_le_div_of_nonneg_right ?_ hms_pos.le
      have hle : theta' i ≤ Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ theta' :=
        Finset.le_sup' theta' (Finset.mem_univ i)
      linarith
    · obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup'
        (⟨⟨0, hm⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin m)).Nonempty) theta'
      have hle :
          russellObj (fun j ↦ if j = i₀ then theta' i₀ else 1) (fun _ : Fin s ↦ (1 : ℝ)) ≤
          Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun i ↦
            russellObj (fun j ↦ if j = i then theta' i else 1) (fun _ : Fin s ↦ (1 : ℝ)) :=
        Finset.le_sup'
          (fun i ↦ russellObj (fun j ↦ if j = i then theta' i else 1) (fun _ : Fin s ↦ (1 : ℝ)))
          (Finset.mem_univ i₀)
      rw [russellObj_axial_input_eq hms] at hle
      have h1 : (m : ℝ) + s - 1 + theta' i₀ = (m : ℝ) + s - holderInputDist Q x y := by
        linarith [hDm_eq, hi₀]
      rwa [h1] at hle
  have hB_eq :
      (Finset.univ.sup' ⟨⟨0, hs⟩, Finset.mem_univ _⟩ fun r ↦
        russellObj (fun _ : Fin m ↦ (1 : ℝ)) (fun q ↦ if q = r then phi' r else 1)) =
      ((m : ℝ) + s - holderOutputDist Q x y / (1 + holderOutputDist Q x y)) / ((m : ℝ) + s) := by
    have hfrac : (m : ℝ) + s - 1 + (1 + holderOutputDist Q x y)⁻¹ =
        (m : ℝ) + s - holderOutputDist Q x y / (1 + holderOutputDist Q x y) := by
      have hne : 1 + holderOutputDist Q x y ≠ 0 := h1Dp_pos.ne'
      field_simp
      ring
    rw [← hfrac]
    refine le_antisymm (Finset.sup'_le _ _ fun r _ ↦ ?_) ?_
    · rw [russellObj_axial_output_eq hms]
      refine div_le_div_of_nonneg_right ?_ hms_pos.le
      have hle : 1 + holderOutputDist Q x y ≤ phi' r := by
        have hinf := Finset.inf'_le phi' (Finset.mem_univ r)
        linarith
      have hinv := inv_anti₀ h1Dp_pos hle
      linarith
    · obtain ⟨r₀, -, hr₀⟩ := Finset.exists_mem_eq_inf'
        (⟨⟨0, hs⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin s)).Nonempty) phi'
      have hle :
          russellObj (fun _ : Fin m ↦ (1 : ℝ)) (fun q ↦ if q = r₀ then phi' r₀ else 1) ≤
          Finset.univ.sup' ⟨⟨0, hs⟩, Finset.mem_univ _⟩ fun r ↦
            russellObj (fun _ : Fin m ↦ (1 : ℝ)) (fun q ↦ if q = r then phi' r else 1) :=
        Finset.le_sup'
          (fun r ↦ russellObj (fun _ : Fin m ↦ (1 : ℝ)) (fun q ↦ if q = r then phi' r else 1))
          (Finset.mem_univ r₀)
      rw [russellObj_axial_output_eq hms] at hle
      have h1 : (phi' r₀)⁻¹ = (1 + holderOutputDist Q x y)⁻¹ := by
        congr 1
        linarith [hDp_eq, hr₀]
      rwa [h1] at hle
  rw [← weakMaxRM_eq_maxRM hK hm hs hV hU hp hx hy,
    weakMaxRM_eq_max_axial hK hm hs hV hU hp hx hy, hA_eq, hB_eq,
    div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
    ← max_mul_of_nonneg _ _ (inv_nonneg.mpr hms_pos.le), ← div_eq_mul_inv]

/-- A projection $(\bm{\theta}, \bm{\phi})$ at $(\bm{x}, \bm{y})$ relative to $Q$ is an
**input-oriented closest target** if $\bm{\phi} = \bm{e}$,
$(\sum_i \theta_i x_i \bm{e}_i, \bm{y}) \in \partial^w(Q)$, $\bm{0} \le \bm{\theta} \le \bm{e}$,
and $\sum_{i=1}^m (1 - \theta_i) = D^-(\bm{x}, \bm{y})$. -/
def IsInputClosestTarget (Q : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (x : Fin m → ℝ) (y : Fin s → ℝ) (theta : Fin m → ℝ) (phi : Fin s → ℝ) : Prop :=
  (∀ r, phi r = 1) ∧ (∀ i, 0 ≤ theta i ∧ theta i ≤ 1) ∧
    (fun i ↦ theta i * x i, y) ∈ weaklyEfficientFrontier Q ∧
    ∑ i, (1 - theta i) = holderInputDist Q x y

/-- Definitional equality for `IsInputClosestTarget`. -/
lemma isInputClosestTarget_def (Q : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (x : Fin m → ℝ) (y : Fin s → ℝ) (theta : Fin m → ℝ) (phi : Fin s → ℝ) :
    IsInputClosestTarget Q x y theta phi =
      ((∀ r, phi r = 1) ∧ (∀ i, 0 ≤ theta i ∧ theta i ≤ 1) ∧
        (fun i ↦ theta i * x i, y) ∈ weaklyEfficientFrontier Q ∧
        ∑ i, (1 - theta i) = holderInputDist Q x y) :=
  rfl

/-- A projection $(\bm{\theta}, \bm{\phi})$ at $(\bm{x}, \bm{y})$ relative to $Q$ is an
**output-oriented closest target** if $\bm{\theta} = \bm{e}$,
$(\bm{x}, \sum_r \phi_r y_r \bm{e}_r) \in \partial^w(Q)$, $\bm{e} \le \bm{\phi}$, and
$\sum_{r=1}^s (\phi_r - 1) = D^+(\bm{x}, \bm{y})$. -/
def IsOutputClosestTarget (Q : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (x : Fin m → ℝ) (y : Fin s → ℝ) (theta : Fin m → ℝ) (phi : Fin s → ℝ) : Prop :=
  (∀ i, theta i = 1) ∧ (∀ r, 1 ≤ phi r) ∧
    (x, fun r ↦ phi r * y r) ∈ weaklyEfficientFrontier Q ∧
    ∑ r, (phi r - 1) = holderOutputDist Q x y

/-- Definitional equality for `IsOutputClosestTarget`. -/
lemma isOutputClosestTarget_def (Q : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (x : Fin m → ℝ) (y : Fin s → ℝ) (theta : Fin m → ℝ) (phi : Fin s → ℝ) :
    IsOutputClosestTarget Q x y theta phi =
      ((∀ i, theta i = 1) ∧ (∀ r, 1 ≤ phi r) ∧
        (x, fun r ↦ phi r * y r) ∈ weaklyEfficientFrontier Q ∧
        ∑ r, (phi r - 1) = holderOutputDist Q x y) :=
  rfl

/-- **Closest-target and no-free-lunch property of max RM projections**:
for any $(\bm{x}, \bm{y}) \in P_{\mathrm{EXFA}} \cap \mathbb{R}^{m+s}_{++}$ and any optimal
solution $(\bm{\theta}^*, \bm{\phi}^*)$ of the max RM DEA model at $(\bm{x}, \bm{y})$:
1) the projection point $(\sum_i \theta^*_i x_i \bm{e}_i, \sum_r \phi^*_r y_r \bm{e}_r)$ is
   either an input-oriented closest target or an output-oriented closest target;
2) every input component is strictly positive: $\theta^*_i > 0$ and $\theta^*_i x_i > 0$ for all
   $i = 1, \dots, m$;
3) the projection point is not a free-lunch vector in $P_{\mathrm{EXFA}}$. -/
theorem maxRMOptimal_closest_target_and_not_freeLunch
    (hK : 0 < K) (hm : 0 < m) (hs : 0 < s)
    {V : Fin K → Fin m → ℝ} {U : Fin K → Fin s → ℝ} {psi : Fin K → ℝ}
    (hV : ∀ k i, 0 < V k i) (hU : ∀ k r, 0 < U k r)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hp : (x, y) ∈ exfaPPS V U psi)
    (hx : ∀ i, 0 < x i) (hy : ∀ r, 0 < y r)
    {thetaStar : Fin m → ℝ} {phiStar : Fin s → ℝ}
    (hopt : IsMaxRMOptimal (exfaPPS V U psi) x y thetaStar phiStar) :
    let Q := exfaPPS V U psi
    let proj : (Fin m → ℝ) × (Fin s → ℝ) := (fun i ↦ thetaStar i * x i, fun r ↦ phiStar r * y r)
    (IsInputClosestTarget Q x y thetaStar phiStar ∨
      IsOutputClosestTarget Q x y thetaStar phiStar) ∧
    (∀ i, 0 < thetaStar i ∧ 0 < proj.1 i) ∧
    ¬ IsFreeLunchPair Q proj := by
  intro Q proj
  have hms : 0 < m + s := by omega
  have hms_pos : (0 : ℝ) < (m : ℝ) + s := by exact_mod_cast hms
  let theta' := axialInputMin Q x y
  let phi' := axialOutputMax Q x y
  let dM : Fin m → ℝ := fun i ↦ 1 - theta' i
  let dP : Fin s → ℝ := fun r ↦ phi' r - 1
  have hcases : (∀ r, phiStar r = 1) ∨ (∀ i, thetaStar i = 1) := by
    by_cases hstrong : (x, y) ∈ stronglyEfficientFrontier Q
    · refine Or.inr fun i ↦ ?_
      by_contra hne1
      have hlt1 : thetaStar i < 1 := lt_of_le_of_ne (hopt.1.1 i).2 hne1
      have hne_pair : proj ≠ (x, y) := by
        intro heq
        have hci := congrArg (fun q : (Fin m → ℝ) × (Fin s → ℝ) ↦ q.1 i) heq
        simp only [proj] at hci
        have h1 : thetaStar i * x i < 1 * x i := mul_lt_mul_of_pos_right hlt1 (hx i)
        linarith
      exact hstrong.2 proj hne_pair
        (fun j ↦ mul_le_of_le_one_left (hx j).le (hopt.1.1 j).2)
        (fun r ↦ le_mul_of_one_le_left (hy r).le (hopt.1.2.1 r))
        hopt.1.2.2.1
    · obtain ⟨hdM_pos, hdP_pos⟩ :=
        axial_pos_of_not_mem_stronglyEfficientFrontier hK hs hV hU hp hx hy hstrong
      have hfeas : IsWeakMaxRMFeasible Q x y thetaStar phiStar :=
        hopt.1.isWeakMaxRMFeasible hms
      let S : ℝ := (∑ i, (1 - thetaStar i) / dM i) + ∑ r, (phiStar r - 1) / dP r
      have hS1 : 1 ≤ S :=
        axial_scaling_factor_ge_one hK hm hs hV hU hp hx hy hfeas hdM_pos hdP_pos
      have hSpos : 0 < S := zero_lt_one.trans_le hS1
      let alpha : ℝ := S⁻¹
      have halpha_pos : 0 < alpha := inv_pos.mpr hSpos
      have halpha_le : alpha ≤ 1 := inv_le_one_of_one_le₀ hS1
      let wM : Fin m → ℝ := fun i ↦ (1 - thetaStar i) / (S * dM i)
      let wP : Fin s → ℝ := fun r ↦ (phiStar r - 1) / (S * dP r)
      have hwM0 : ∀ i, 0 ≤ wM i := fun i ↦
        div_nonneg (sub_nonneg.mpr (hopt.1.1 i).2) (mul_pos hSpos (hdM_pos i)).le
      have hwP0 : ∀ r, 0 ≤ wP r := fun r ↦
        div_nonneg (sub_nonneg.mpr (hopt.1.2.1 r)) (mul_pos hSpos (hdP_pos r)).le
      have hw_sum : (∑ i, wM i) + ∑ r, wP r = 1 := by
        have h1 : ∑ i, wM i = (∑ i, (1 - thetaStar i) / dM i) / S := by
          rw [div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [wM]
          rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_comm S⁻¹, mul_assoc]
        have h2 : ∑ r, wP r = (∑ r, (phiStar r - 1) / dP r) / S := by
          rw [div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          dsimp only [wP]
          rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_comm S⁻¹, mul_assoc]
        rw [h1, h2, ← add_div]
        exact div_self hSpos.ne'
      let w : Fin m ⊕ Fin s → ℝ := Sum.elim wM wP
      let t : Fin m ⊕ Fin s → ℝ := Sum.elim (fun _ ↦ 0) dP
      have hw0 : ∀ z ∈ Finset.univ, 0 ≤ w z := fun z _ ↦ by
        rcases z with i | r
        · exact hwM0 i
        · exact hwP0 r
      have hw1 : ∑ z : Fin m ⊕ Fin s, w z = 1 := by
        simpa [Fintype.sum_sum_type, w] using hw_sum
      have ht0 : ∀ z ∈ Finset.univ, 0 ≤ t z := fun z _ ↦ by
        rcases z with i | r
        · exact le_rfl
        · exact (hdP_pos r).le
      let T : ℝ := ∑ z : Fin m ⊕ Fin s, w z * t z
      have hT0 : 0 ≤ T := Finset.sum_nonneg fun z hz ↦ mul_nonneg (hw0 z hz) (ht0 z hz)
      have hid := inv_one_add_tangent_identity Finset.univ w t hw1 ht0 hT0
      have hT_eq : T = alpha * ∑ r, (phiStar r - 1) := by
        simp only [T, Fintype.sum_sum_type, w, t, Sum.elim_inl, Sum.elim_inr, mul_zero,
          Finset.sum_const_zero, zero_add, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hdPne : dP r ≠ 0 := (hdP_pos r).ne'
        simp only [wP, alpha]
        field_simp
      have hRHS_eq : ∑ z : Fin m ⊕ Fin s, w z * (1 + t z)⁻¹ =
          (∑ i, wM i) + ∑ r, wP r * (phi' r)⁻¹ := by
        simp only [Fintype.sum_sum_type, w, t, Sum.elim_inl, Sum.elim_inr, add_zero, inv_one,
          mul_one]
        congr 1
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have : 1 + dP r = phi' r := by simp [dP]
        rw [this]
      have htheta_step : ∑ i, thetaStar i ≤ (m : ℝ) - alpha * ∑ i, (1 - thetaStar i) := by
        have h1 : ∀ i, thetaStar i ≤ 1 - alpha * (1 - thetaStar i) := fun i ↦ by
          have h0 : 0 ≤ 1 - thetaStar i := sub_nonneg.mpr (hopt.1.1 i).2
          linarith [mul_le_of_le_one_left h0 halpha_le]
        calc ∑ i, thetaStar i ≤ ∑ i : Fin m, (1 - alpha * (1 - thetaStar i)) :=
              Finset.sum_le_sum fun i _ ↦ h1 i
          _ = (m : ℝ) - alpha * ∑ i, (1 - thetaStar i) := by
              simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
                mul_one, ← Finset.mul_sum]
      have halpha_theta_eq : alpha * ∑ i, (1 - thetaStar i) = ∑ i, wM i * dM i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hdMne : dM i ≠ 0 := (hdM_pos i).ne'
        simp only [wM, alpha]
        field_simp
      have hphi_step :
          ∑ r, (phiStar r)⁻¹ ≤ (s : ℝ) - 1 + (1 + alpha * ∑ r, (phiStar r - 1))⁻¹ := by
        have hinv_alpha : ∀ r, (phiStar r)⁻¹ ≤ (1 + alpha * (phiStar r - 1))⁻¹ := by
          intro r
          refine inv_anti₀
            (by linarith [mul_nonneg halpha_pos.le (sub_nonneg.mpr (hopt.1.2.1 r))]) ?_
          linarith [mul_le_of_le_one_left (sub_nonneg.mpr (hopt.1.2.1 r)) halpha_le]
        calc ∑ r, (phiStar r)⁻¹ ≤ ∑ r, (1 + alpha * (phiStar r - 1))⁻¹ :=
              Finset.sum_le_sum fun r _ ↦ hinv_alpha r
          _ ≤ (s : ℝ) - 1 + (1 + ∑ r, alpha * (phiStar r - 1))⁻¹ :=
              inv_sum_one_add_le (fun r ↦ alpha * (phiStar r - 1))
                fun r ↦ mul_nonneg halpha_pos.le (sub_nonneg.mpr (hopt.1.2.1 r))
          _ = (s : ℝ) - 1 + (1 + alpha * ∑ r, (phiStar r - 1))⁻¹ := by
              rw [← Finset.mul_sum]
      let M := weakMaxRM Q x y
      have hred := weakMaxRM_eq_max_axial hK hm hs hV hU hp hx hy
      have hin_mul : ∀ i : Fin m, (m : ℝ) + s - dM i ≤ ((m : ℝ) + s) * M := by
        intro i
        have h1 :
            russellObj (fun j ↦ if j = i then theta' i else 1) (fun _ : Fin s ↦ (1 : ℝ)) ≤ M := by
          dsimp only [M]
          rw [hred]
          exact (Finset.le_sup' (f := fun i' ↦
            russellObj (fun j ↦ if j = i' then theta' i' else 1) (fun _ : Fin s ↦ (1 : ℝ)))
            (Finset.mem_univ i)).trans (le_max_left _ _)
        rw [russellObj_axial_input_eq hms, div_le_iff₀ hms_pos] at h1
        have heq : (m : ℝ) + s - dM i = (m : ℝ) + s - 1 + theta' i := by simp [dM]; ring
        linarith
      have hout_mul : ∀ r : Fin s, (m : ℝ) + s - 1 + (phi' r)⁻¹ ≤ ((m : ℝ) + s) * M := by
        intro r
        have h1 :
            russellObj (fun _ : Fin m ↦ (1 : ℝ)) (fun q ↦ if q = r then phi' r else 1) ≤ M := by
          dsimp only [M]
          rw [hred]
          exact (Finset.le_sup' (f := fun r' ↦
            russellObj (fun _ : Fin m ↦ (1 : ℝ)) (fun q ↦ if q = r' then phi' r' else 1))
            (Finset.mem_univ r)).trans (le_max_right _ _)
        rw [russellObj_axial_output_eq hms, div_le_iff₀ hms_pos] at h1
        linarith
      have hweighted : (∑ i, wM i * ((m : ℝ) + s - dM i)) +
          (∑ r, wP r * ((m : ℝ) + s - 1 + (phi' r)⁻¹)) ≤ ((m : ℝ) + s) * M := by
        calc (∑ i, wM i * ((m : ℝ) + s - dM i)) +
              (∑ r, wP r * ((m : ℝ) + s - 1 + (phi' r)⁻¹))
            ≤ (∑ i, wM i * (((m : ℝ) + s) * M)) +
                (∑ r, wP r * (((m : ℝ) + s) * M)) := by
              refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_)
                (Finset.sum_le_sum fun r _ ↦ ?_)
              · exact mul_le_mul_of_nonneg_left (hin_mul i) (hwM0 i)
              · exact mul_le_mul_of_nonneg_left (hout_mul r) (hwP0 r)
          _ = ((∑ i, wM i) + ∑ r, wP r) * (((m : ℝ) + s) * M) := by
              simp only [← Finset.sum_mul]
              ring
          _ = ((m : ℝ) + s) * M := by rw [hw_sum, one_mul]
      have hweighted_eq : (∑ i, wM i * ((m : ℝ) + s - dM i)) +
          (∑ r, wP r * ((m : ℝ) + s - 1 + (phi' r)⁻¹)) =
          (m : ℝ) + s - 1 + ((∑ i, wM i) - alpha * ∑ i, (1 - thetaStar i) +
            ∑ r, wP r * (phi' r)⁻¹) := by
        have hA : ∑ i, wM i * ((m : ℝ) + s - dM i) =
            (∑ i, wM i) * ((m : ℝ) + s) - alpha * ∑ i, (1 - thetaStar i) := by
          rw [halpha_theta_eq]
          simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        have hB : ∑ r, wP r * ((m : ℝ) + s - 1 + (phi' r)⁻¹) =
            (∑ r, wP r) * ((m : ℝ) + s - 1) + ∑ r, wP r * (phi' r)⁻¹ := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        rw [hA, hB]
        have hwP_eq : ∑ r, wP r = 1 - ∑ i, wM i := by linarith
        rw [hwP_eq]
        ring
      have hM_eq : ((m : ℝ) + s) * M = ∑ i, thetaStar i + ∑ r, (phiStar r)⁻¹ := by
        have h1 : M = russellObj thetaStar phiStar :=
          (weakMaxRM_eq_maxRM hK hm hs hV hU hp hx hy).trans hopt.maxRM_eq
        rw [h1, russellObj_def, mul_div_cancel₀ _ hms_pos.ne']
      let rem : ℝ := ∑ z : Fin m ⊕ Fin s,
        w z * (t z - ∑ z', w z' * t z') ^ 2 / ((1 + t z) * (1 + ∑ z', w z' * t z') ^ 2)
      have hrem_nonneg : 0 ≤ rem := Finset.sum_nonneg fun z hz ↦
        div_nonneg (mul_nonneg (hw0 z hz) (sq_nonneg _))
          (mul_nonneg (by linarith [ht0 z hz]) (sq_nonneg _))
      have hrem_le : rem ≤ 0 := by
        have hT_eq' : (∑ z : Fin m ⊕ Fin s, w z * t z) = alpha * ∑ r, (phiStar r - 1) := hT_eq
        dsimp only [rem]
        rw [← hid, hRHS_eq, hT_eq']
        linarith
      have hrem0 : rem = 0 := le_antisymm hrem_le hrem_nonneg
      rcases hT0.eq_or_lt with hT0_eq | hT_pos
      · refine Or.inl fun r ↦ ?_
        have hsum0 : ∑ q, (phiStar q - 1) = 0 := by
          have hmul0 : alpha * ∑ q, (phiStar q - 1) = 0 := hT_eq.symm.trans hT0_eq.symm
          exact (mul_eq_zero.mp hmul0).resolve_left halpha_pos.ne'
        have hle : phiStar r - 1 ≤ 0 := by
          rw [← hsum0]
          exact Finset.single_le_sum (fun q _ ↦ sub_nonneg.mpr (hopt.1.2.1 q))
            (Finset.mem_univ r)
        linarith [hopt.1.2.1 r]
      · refine Or.inr fun i ↦ ?_
        have hterm0 : wM i * (0 - T) ^ 2 / ((1 + 0) * (1 + T) ^ 2) = 0 := by
          have hnonneg : ∀ z ∈ Finset.univ,
              0 ≤ w z * (t z - ∑ z', w z' * t z') ^ 2 /
                ((1 + t z) * (1 + ∑ z', w z' * t z') ^ 2) := fun z hz ↦
            div_nonneg (mul_nonneg (hw0 z hz) (sq_nonneg _))
              (mul_nonneg (by linarith [ht0 z hz]) (sq_nonneg _))
          have hle := Finset.single_le_sum hnonneg (Finset.mem_univ (Sum.inl i))
          have hterm_eq : w (Sum.inl i) * (t (Sum.inl i) - ∑ z', w z' * t z') ^ 2 /
              ((1 + t (Sum.inl i)) * (1 + ∑ z', w z' * t z') ^ 2) = 0 :=
            le_antisymm (hle.trans hrem0.le) (hnonneg (Sum.inl i) (Finset.mem_univ _))
          simpa only [w, t, Sum.elim_inl, T] using hterm_eq
        have hwMi0 : wM i = 0 := by
          have hden_ne : ((1 + 0) * (1 + T) ^ 2 : ℝ) ≠ 0 := by positivity
          have hnum0 : wM i * (0 - T) ^ 2 = 0 := (div_eq_zero_iff.mp hterm0).resolve_right hden_ne
          have hsq_ne : ((0 - T) ^ 2 : ℝ) ≠ 0 := by
            have : (0 - T : ℝ) ≠ 0 := by linarith
            exact pow_ne_zero 2 this
          exact (mul_eq_zero.mp hnum0).resolve_right hsq_ne
        have hnum0 : 1 - thetaStar i = 0 :=
          (div_eq_zero_iff.mp hwMi0).resolve_right (mul_pos hSpos (hdM_pos i)).ne'
        linarith
  have hclosest_and_pos :
      (IsInputClosestTarget Q x y thetaStar phiStar ∨
        IsOutputClosestTarget Q x y thetaStar phiStar) ∧
      (∀ i, 0 < thetaStar i) := by
    rcases hcases with hphi1 | htheta1
    · have hphi_fun : phiStar = fun _ ↦ 1 := funext hphi1
      have hweak_in : (fun i ↦ thetaStar i * x i, y) ∈ weaklyEfficientFrontier Q := by
        have h1 := stronglyEfficientFrontier_subset_weaklyEfficientFrontier hms Q hopt.1.2.2
        have h2 : proj = (fun i ↦ thetaStar i * x i, y) := by
          ext j
          · rfl
          · simp [proj, hphi1]
        exact h2 ▸ h1
      have hge_Dm : holderInputDist Q x y ≤ ∑ i, (1 - thetaStar i) := by
        rw [holderInputDist_eq_one_sub_max hK hm hs hV hU hp hx hy]
        have h1 := axial_input_sum_ge_min hK hm hs hV hU hp hx hy hopt.1.1 hweak_in
        have h2 : 1 - Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ theta' ≤
            Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ dM := by
          refine Finset.le_inf' _ _ fun i _ ↦ ?_
          exact sub_le_sub_left (Finset.le_sup' theta' (Finset.mem_univ i)) 1
        exact h2.trans h1
      have hformula := maxRM_eq_holderDist_formula hK hm hs hV hU hp hx hy
      have hmax_le : ((m : ℝ) + s - holderInputDist Q x y) / ((m : ℝ) + s) ≤
          maxRM Q x y := by
        rw [hformula]
        exact div_le_div_of_nonneg_right (le_max_left _ _) hms_pos.le
      have hobj_eq : maxRM Q x y = ((m : ℝ) + s - ∑ i, (1 - thetaStar i)) / ((m : ℝ) + s) := by
        rw [hopt.maxRM_eq, russellObj_def, hphi_fun]
        simp only [inv_one, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
        congr 1
        have hsum_split : (∑ i : Fin m, thetaStar i) + ∑ i : Fin m, (1 - thetaStar i) = m := by
          rw [← Finset.sum_add_distrib]
          simp
        linarith
      have hle_Dm : ∑ i, (1 - thetaStar i) ≤ holderInputDist Q x y := by
        rw [hobj_eq] at hmax_le
        have h1 := (div_le_div_iff_of_pos_right hms_pos).mp hmax_le
        linarith
      have hsum_eq : ∑ i, (1 - thetaStar i) = holderInputDist Q x y := le_antisymm hle_Dm hge_Dm
      have hsum_lt_one : ∑ i, (1 - thetaStar i) < 1 := by
        let r₀ : Fin s := ⟨0, hs⟩
        have hphi_pos : 0 < phi' r₀ :=
          lt_of_lt_of_le zero_lt_one (isGreatest_axialOutputMax_exfaPPS hK hU hp hy r₀).1.1
        have hlt1 : ((m : ℝ) + s - 1) / ((m : ℝ) + s) <
            russellObj (fun _ : Fin m ↦ (1 : ℝ)) (fun q ↦ if q = r₀ then phi' r₀ else 1) := by
          rw [russellObj_axial_output_eq hms]
          exact div_lt_div_of_pos_right (by linarith [inv_pos.mpr hphi_pos]) hms_pos
        have hle2 :
            russellObj (fun _ : Fin m ↦ (1 : ℝ)) (fun q ↦ if q = r₀ then phi' r₀ else 1) ≤
              weakMaxRM Q x y := by
          rw [weakMaxRM_eq_max_axial hK hm hs hV hU hp hx hy]
          exact (Finset.le_sup'
            (fun r ↦ russellObj (fun _ : Fin m ↦ (1 : ℝ)) (fun q ↦ if q = r then phi' r else 1))
            (Finset.mem_univ r₀)).trans (le_max_right _ _)
        have hlt3 : ((m : ℝ) + s - 1) / ((m : ℝ) + s) <
            ((m : ℝ) + s - ∑ i, (1 - thetaStar i)) / ((m : ℝ) + s) := by
          rw [← hobj_eq, ← weakMaxRM_eq_maxRM hK hm hs hV hU hp hx hy]
          exact hlt1.trans_le hle2
        have h1 := (div_lt_div_iff_of_pos_right hms_pos).mp hlt3
        linarith
      refine ⟨Or.inl ⟨hphi1, hopt.1.1, hweak_in, hsum_eq⟩, fun i ↦ ?_⟩
      have hle_sum : 1 - thetaStar i ≤ ∑ j, (1 - thetaStar j) :=
        Finset.single_le_sum (fun j _ ↦ sub_nonneg.mpr (hopt.1.1 j).2) (Finset.mem_univ i)
      linarith
    · have htheta_fun : thetaStar = fun _ ↦ 1 := funext htheta1
      have hweak_out : (x, fun r ↦ phiStar r * y r) ∈ weaklyEfficientFrontier Q := by
        have h1 := stronglyEfficientFrontier_subset_weaklyEfficientFrontier hms Q hopt.1.2.2
        have h2 : proj = (x, fun r ↦ phiStar r * y r) := by
          ext i
          · simp [proj, htheta1]
          · rfl
        exact h2 ▸ h1
      let P : ℝ := ∑ r, (phiStar r - 1)
      have hge_Dp : holderOutputDist Q x y ≤ P := by
        rw [holderOutputDist_eq_min_sub_one hK hm hs hV hU hp hx hy]
        have h1 := axial_output_sum_ge_min hK hm hs hV hU hp hx hy hopt.1.2.1 hweak_out
        have h2 : Finset.univ.inf' ⟨⟨0, hs⟩, Finset.mem_univ _⟩ phi' - 1 ≤
            Finset.univ.inf' ⟨⟨0, hs⟩, Finset.mem_univ _⟩ dP := by
          refine Finset.le_inf' _ _ fun r _ ↦ ?_
          exact sub_le_sub_right (Finset.inf'_le phi' (Finset.mem_univ r)) 1
        exact h2.trans h1
      have hDp_nonneg : 0 ≤ holderOutputDist Q x y :=
        holderOutputDist_nonneg hK hm hs hV hU hp hx hy
      have h1Dp_pos : 0 < 1 + holderOutputDist Q x y := by linarith
      have hinv_le : (1 + P)⁻¹ ≤ (1 + holderOutputDist Q x y)⁻¹ :=
        inv_anti₀ h1Dp_pos (by linarith)
      have hsum_inv_le : ∑ r, (phiStar r)⁻¹ ≤ (s : ℝ) - 1 + (1 + P)⁻¹ := by
        have heq : (∑ r, (phiStar r)⁻¹) = ∑ r, (1 + (phiStar r - 1))⁻¹ := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          ring_nf
        rw [heq]
        exact inv_sum_one_add_le (fun r ↦ phiStar r - 1) fun r ↦ sub_nonneg.mpr (hopt.1.2.1 r)
      have hformula := maxRM_eq_holderDist_formula hK hm hs hV hU hp hx hy
      have hmax_le :
          ((m : ℝ) + s - holderOutputDist Q x y / (1 + holderOutputDist Q x y)) / ((m : ℝ) + s) ≤
            maxRM Q x y := by
        rw [hformula]; exact div_le_div_of_nonneg_right (le_max_right _ _) hms_pos.le
      have hfrac : (m : ℝ) + s - 1 + (1 + holderOutputDist Q x y)⁻¹ =
          (m : ℝ) + s - holderOutputDist Q x y / (1 + holderOutputDist Q x y) := by
        have hne : 1 + holderOutputDist Q x y ≠ 0 := h1Dp_pos.ne'
        field_simp; ring
      have hobj_eq : maxRM Q x y = ((m : ℝ) + ∑ r, (phiStar r)⁻¹) / ((m : ℝ) + s) := by
        rw [hopt.maxRM_eq, russellObj_def, htheta_fun]; simp
      have hinv_ge : (1 + holderOutputDist Q x y)⁻¹ ≤ (1 + P)⁻¹ := by
        rw [← hfrac, hobj_eq] at hmax_le
        linarith [(div_le_div_iff_of_pos_right hms_pos).mp hmax_le]
      have h1P_eq : 1 + P = 1 + holderOutputDist Q x y :=
        inv_inj.mp (le_antisymm hinv_le hinv_ge)
      have hsum_eq : ∑ r, (phiStar r - 1) = holderOutputDist Q x y := by linarith
      refine ⟨Or.inr ⟨htheta1, hopt.1.2.1, hweak_out, hsum_eq⟩, fun i ↦ ?_⟩
      rw [htheta1 i]; exact zero_lt_one
  refine ⟨hclosest_and_pos.1,
    fun i ↦ ⟨hclosest_and_pos.2 i, mul_pos (hclosest_and_pos.2 i) (hx i)⟩, ?_⟩
  rintro ⟨_, hzero, _, _⟩
  exact (mul_pos (hclosest_and_pos.2 ⟨0, hm⟩) (hx ⟨0, hm⟩)).ne' (congrFun hzero ⟨0, hm⟩)

/-- On $P_{\mathrm{EXFA}}$ with strictly positive inputs $\bm{x} \in \mathbb{R}^m_{++}$, the
output-oriented least-distance inefficiency measure $H^+(\bm{x}, \bm{y})$ coincides with the
commensurable Hölder output distance $D^+(\bm{x}, \bm{y})$. -/
theorem outputLeastDistIneff_eq_holderOutputDist (hK : 0 < K) (hm : 0 < m) (hs : 0 < s)
    {V : Fin K → Fin m → ℝ} {U : Fin K → Fin s → ℝ} {psi : Fin K → ℝ}
    (hV : ∀ k i, 0 < V k i) (hU : ∀ k r, 0 < U k r)
    {x : Fin m → ℝ} (hx : ∀ i, 0 < x i) (y : Fin s → ℝ) :
    outputLeastDistIneff (exfaPPS V U psi) x y = holderOutputDist (exfaPPS V U psi) x y := by
  rw [outputLeastDistIneff_def, holderOutputDist_def]
  congr 1
  ext d
  refine exists_congr fun phi ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ ⟨?_, ?_⟩
  · exact fun h ↦ stronglyEfficientFrontier_subset_weaklyEfficientFrontier (by omega) _ h
  · exact fun h ↦
      mem_stronglyEfficientFrontier_of_mem_weaklyEfficientFrontier_of_pos_input hK hm hs hV hU h hx

/-- Direct specialization of $G^w = G$, $0 < G \le 1$, and strong monotonicity of $G$ to points of
`vrsPPS X Y` when $P_{\mathrm{EXFA}}$ is formed from FDEFs of `vrsPPS X Y`. -/
theorem vrsPPS_fdef_maxRM_eq_and_mono {n : ℕ} (hn : 0 < n) (hK : 0 < K) (hm : 0 < m) (hs : 0 < s)
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    (hX : ∀ j i, 0 < X j i) (hY : ∀ j r, 0 < Y j r)
    {V : Fin K → Fin m → ℝ} {U : Fin K → Fin s → ℝ} {psi : Fin K → ℝ}
    (hSupp : ∀ k p, p ∈ vrsPPS X Y → -(V k ⬝ᵥ p.1) + U k ⬝ᵥ p.2 - psi k ≤ 0)
    (hFDEF : ∀ k : Fin K,
      IsFDEF (vrsPPS X Y) {p ∈ vrsPPS X Y | -(V k ⬝ᵥ p.1) + U k ⬝ᵥ p.2 - psi k = 0})
    {x₁ x₂ : Fin m → ℝ} {y₁ y₂ : Fin s → ℝ}
    (hp₁ : (x₁, y₁) ∈ vrsPPS X Y) (hp₂ : (x₂, y₂) ∈ vrsPPS X Y)
    (hy₁ : ∀ r, 0 < y₁ r) (hy₂ : ∀ r, 0 < y₂ r)
    (hdomX : x₁ ≤ x₂) (hdomY : y₂ ≤ y₁) (hne : (x₁, y₁) ≠ (x₂, y₂)) :
    let Q := exfaPPS V U psi
    weakMaxRM Q x₁ y₁ = maxRM Q x₁ y₁ ∧
      0 < maxRM Q x₁ y₁ ∧ maxRM Q x₁ y₁ ≤ 1 ∧
      maxRM Q x₂ y₂ < maxRM Q x₁ y₁ := by
  have hVU : ∀ k, (∀ i, 0 < V k i) ∧ ∀ r, 0 < U k r := fun k ↦
    pos_weights_of_isEfficientFace (fun j i ↦ (hX j i).le) hY (hFDEF k).2.1 (hFDEF k).1.2
      (hSupp k) rfl
  have hV : ∀ k i, 0 < V k i := fun k ↦ (hVU k).1
  have hU : ∀ k r, 0 < U k r := fun k ↦ (hVU k).2
  have hsub := vrsPPS_subset_exfaPPS hSupp
  have hx₁ := pos_input_of_mem_vrsPPS hn hX hp₁
  have hx₂ := pos_input_of_mem_vrsPPS hn hX hp₂
  exact ⟨weakMaxRM_eq_maxRM hK hm hs hV hU (hsub hp₁) hx₁ hy₁,
    (maxRM_pos_and_le_one hK hm hs hV hU (hsub hp₁) hx₁ hy₁).1,
    (maxRM_pos_and_le_one hK hm hs hV hU (hsub hp₁) hx₁ hy₁).2,
    maxRM_strict_anti_of_dominates hK hm hs hV hU (hsub hp₁) (hsub hp₂) hx₁ hy₁ hx₂ hy₂
      hdomX hdomY hne⟩

end HolderDistanceAndClosestTarget

end Papers.arxiv_2312_15422
