module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Brown, Thomas M. Bendall, Ian Boutle,
   Thomas Melvin, Ben Shipway, "Physics-Dynamics-Chemistry Coupling Across Different Meshes in
   LFRic-Atmosphere: Formulation and Idealised Tests", arXiv:2310.01255,
   https://arxiv.org/abs/2310.01255. Original paper copyright (c) 2023 the author(s) and Crown
   Copyright, Met Office, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2310_01255.ScalarAndWindOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vertically-Shifted Mesh Operators for Moisture Mapping

This module formalizes the vertically-shifted density operator $\mathcal{Q}$, the vertical
mixing-ratio shift operator $\mathcal{M}$, and its linear-extrapolation inverse $\mathcal{M}^{-1}$
from Section 4.5 of Brown, Bendall, Boutle, Melvin, and Shipway (`arXiv:2310.01255`), using
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2310_01255.shiftedDensityOp`: Vertically-shifted density operator $\mathcal{Q}$
  (repaired interior indexing $k - 1, k$), boundary/interior characterizations
  (`shiftedDensityOp_zero_k`, `shiftedDensityOp_last_k`, `shiftedDensityOp_int_k`), mass
  conservation (`shiftedDensityOp_mass_conservation`), constant preservation, nonnegativity, and
  commutation with `densityRestriction` and `densityIdentification`.
- `Papers.arxiv_2310_01255.shiftMixingRatioOp`,
  `Papers.arxiv_2310_01255.unShiftMixingRatioOp`: Vertical mixing-ratio operator $\mathcal{M}$
  and linear-extrapolation inverse $\mathcal{M}^{-1}$, boundary/interior lemmas, constant
  preservation, nonnegativity, mutual inversion (`unShiftMixingRatioOp_shiftMixingRatioOp`,
  `shiftMixingRatioOp_unShiftMixingRatioOp`), column-scaling (`shiftMixingRatioOp_mul_col`,
  `unShiftMixingRatioOp_mul_col`), and product-slice reductions (`shiftMixingRatioOp_comp_prod_eq`,
  `unShiftMixingRatioOp_comp_prod_eq`).

## Source correspondence

- Section 4.5 (`main.tex:658-696`): Operators $\mathcal{Q}$,
  $\mathcal{M}$, $\mathcal{M}^{-1}$, Eq. (38), and commutation with
  $\mathcal{A}_\rho$ and $\mathcal{I}_\rho$.

## Formalization Notes

- Section 4.5, Eq. (38) (`main.tex:662-666`): `shiftedDensityOp` implements the repaired
  interior primary indexing $k - 1, k$ (replacing the literal printed $k, k + 1$ indexing, which
  is formally disproved in `Papers/arxiv_2310_01255/TestCasesAndErrata.lean`).
-/

public section

namespace Papers.arxiv_2310_01255

section ShiftedMeshOperators

variable {ι : Type*}

/-- Vertically-shifted density operator $\mathcal{Q} : \mathbb{V}_\rho \to
\widetilde{\mathbb{V}}_\rho$ (Section 4.5, repaired Eq. (38) and Eq. (39) at
`main.tex:662-672`), mapping primary-mesh densities on `Fin N_k`
layers (`V`) to shifted-mesh densities on `Fin (N_k + 1)` layers (`Vtilde`). -/
noncomputable def shiftedDensityOp {N_k : ℕ} (V : ι → Fin N_k → ℝ)
    (Vtilde : ι → Fin (N_k + 1) → ℝ) :
    (ι → Fin N_k → ℝ) →ₗ[ℝ] (ι → Fin (N_k + 1) → ℝ) where
  toFun rho i k :=
    if k.val = 0 then
      if hN : 0 < N_k then (rho i ⟨0, hN⟩ * V i ⟨0, hN⟩) / (2 * Vtilde i k) else 0
    else if htop : k.val = N_k then
      if hN : 0 < N_k then
        (rho i ⟨N_k - 1, Nat.sub_lt hN Nat.one_pos⟩ *
          V i ⟨N_k - 1, Nat.sub_lt hN Nat.one_pos⟩) / (2 * Vtilde i k)
      else 0
    else
      have hk : k.val < N_k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) htop
      have hk_pred : k.val - 1 < N_k := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hk
      (rho i ⟨k.val - 1, hk_pred⟩ * V i ⟨k.val - 1, hk_pred⟩ +
        rho i ⟨k.val, hk⟩ * V i ⟨k.val, hk⟩) / (2 * Vtilde i k)
  map_add' rho₁ rho₂ := by ext i k; dsimp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c rho := by
    ext i k; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

theorem shiftedDensityOp_def {N_k : ℕ} (V : ι → Fin N_k → ℝ)
    (Vtilde : ι → Fin (N_k + 1) → ℝ) :
    (shiftedDensityOp V Vtilde : (ι → Fin N_k → ℝ) → (ι → Fin (N_k + 1) → ℝ)) =
      fun rho i k =>
        if k.val = 0 then
          if hN : 0 < N_k then (rho i ⟨0, hN⟩ * V i ⟨0, hN⟩) / (2 * Vtilde i k) else 0
        else if htop : k.val = N_k then
          if hN : 0 < N_k then
            (rho i ⟨N_k - 1, Nat.sub_lt hN Nat.one_pos⟩ *
              V i ⟨N_k - 1, Nat.sub_lt hN Nat.one_pos⟩) / (2 * Vtilde i k)
          else 0
        else
          have hk : k.val < N_k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) htop
          have hk_pred : k.val - 1 < N_k := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hk
          (rho i ⟨k.val - 1, hk_pred⟩ * V i ⟨k.val - 1, hk_pred⟩ +
            rho i ⟨k.val, hk⟩ * V i ⟨k.val, hk⟩) / (2 * Vtilde i k) := by rfl

@[simp]
theorem shiftedDensityOp_apply {N_k : ℕ} (V : ι → Fin N_k → ℝ)
    (Vtilde : ι → Fin (N_k + 1) → ℝ) (rho : ι → Fin N_k → ℝ) (i : ι) (k : Fin (N_k + 1)) :
    shiftedDensityOp V Vtilde rho i k =
      if k.val = 0 then
        if hN : 0 < N_k then (rho i ⟨0, hN⟩ * V i ⟨0, hN⟩) / (2 * Vtilde i k) else 0
      else if htop : k.val = N_k then
        if hN : 0 < N_k then
          (rho i ⟨N_k - 1, Nat.sub_lt hN Nat.one_pos⟩ *
            V i ⟨N_k - 1, Nat.sub_lt hN Nat.one_pos⟩) / (2 * Vtilde i k)
        else 0
      else
        have hk : k.val < N_k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) htop
        have hk_pred : k.val - 1 < N_k := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hk
        (rho i ⟨k.val - 1, hk_pred⟩ * V i ⟨k.val - 1, hk_pred⟩ +
          rho i ⟨k.val, hk⟩ * V i ⟨k.val, hk⟩) / (2 * Vtilde i k) := by
  rw [shiftedDensityOp_def]

/-- Bottom-boundary evaluation of `shiftedDensityOp` when $0 < N_k$:
$\mathcal{Q}[\rho]|_i^0 = (\rho|_i^0 V_i^0) / (2 \widetilde{V}_i^0)$. -/
theorem shiftedDensityOp_zero_k {N_k : ℕ} (hN : 0 < N_k) (V : ι → Fin N_k → ℝ)
    (Vtilde : ι → Fin (N_k + 1) → ℝ) (rho : ι → Fin N_k → ℝ) (i : ι) :
    shiftedDensityOp V Vtilde rho i 0 =
      (rho i ⟨0, hN⟩ * V i ⟨0, hN⟩) / (2 * Vtilde i 0) := by simp [hN]

/-- Top-boundary evaluation of `shiftedDensityOp` when $0 < N_k$:
$\mathcal{Q}[\rho]|_i^{N_k} = (\rho|_i^{N_k - 1} V_i^{N_k - 1}) / (2 \widetilde{V}_i^{N_k})$. -/
theorem shiftedDensityOp_last_k {N_k : ℕ} (hN : 0 < N_k) (V : ι → Fin N_k → ℝ)
    (Vtilde : ι → Fin (N_k + 1) → ℝ) (rho : ι → Fin N_k → ℝ) (i : ι) :
    shiftedDensityOp V Vtilde rho i ⟨N_k, Nat.lt_succ_self N_k⟩ =
      (rho i ⟨N_k - 1, Nat.sub_lt hN Nat.one_pos⟩ *
        V i ⟨N_k - 1, Nat.sub_lt hN Nat.one_pos⟩) /
        (2 * Vtilde i ⟨N_k, Nat.lt_succ_self N_k⟩) := by
  have hne : N_k ≠ 0 := Nat.ne_of_gt hN
  simp [hN, hne]

/-- Interior evaluation of `shiftedDensityOp` for $0 < k < N_k$:
$\mathcal{Q}[\rho]|_i^k = (\rho|_i^{k-1} V_i^{k-1} + \rho|_i^k V_i^k) / (2\widetilde{V}_i^k)$. -/
theorem shiftedDensityOp_int_k {N_k : ℕ} (V : ι → Fin N_k → ℝ)
    (Vtilde : ι → Fin (N_k + 1) → ℝ) (rho : ι → Fin N_k → ℝ) (i : ι)
    {k : Fin (N_k + 1)} (hk0 : 0 < k.val) (hkN : k.val < N_k) :
    shiftedDensityOp V Vtilde rho i k =
      (rho i ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hkN⟩ *
          V i ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hkN⟩ +
        rho i ⟨k.val, hkN⟩ * V i ⟨k.val, hkN⟩) / (2 * Vtilde i k) := by
  have h0 : k.val ≠ 0 := Nat.ne_of_gt hk0
  have hN : k.val ≠ N_k := Nat.ne_of_lt hkN
  simp [h0, hN]

/-- Vertical column mass conservation of `shiftedDensityOp` (Section 4.5): when $1 \le N_k$ and
shifted cell volumes are nonzero, $\sum_{k=0}^{N_k} \mathcal{Q}[\rho]|_i^k \widetilde{V}_i^k =
\sum_{r=0}^{N_k-1} \rho|_i^r V_i^r$. -/
theorem shiftedDensityOp_mass_conservation {N_k : ℕ} (hN : 1 ≤ N_k) (V : ι → Fin N_k → ℝ)
    {Vtilde : ι → Fin (N_k + 1) → ℝ} (rho : ι → Fin N_k → ℝ) {i : ι}
    (hVt : ∀ k : Fin (N_k + 1), Vtilde i k ≠ 0) :
    ∑ k : Fin (N_k + 1), shiftedDensityOp V Vtilde rho i k * Vtilde i k =
      ∑ r : Fin N_k, rho i r * V i r := by
  let f : Fin N_k → ℝ := fun r => rho i r * V i r
  have hterm : ∀ k : Fin (N_k + 1),
      shiftedDensityOp V Vtilde rho i k * Vtilde i k =
        (if hk0 : k.val = 0 then (0 : ℝ) else f ⟨k.val - 1, by omega⟩ / 2) +
        (if hkN : k.val < N_k then f ⟨k.val, hkN⟩ / 2 else (0 : ℝ)) := by
    intro k
    by_cases hk0 : k.val = 0
    · rw [(Fin.ext hk0 : k = 0), shiftedDensityOp_zero_k hN]
      have hk_lt : (0 : ℕ) < N_k := hN
      simp only [Fin.val_zero, ↓reduceDIte, hk_lt, zero_add, f]
      field_simp [hVt 0]
    · by_cases htop : k.val = N_k
      · rw [(Fin.ext htop : k = ⟨N_k, Nat.lt_succ_self N_k⟩), shiftedDensityOp_last_k hN]
        have hne : N_k ≠ 0 := Nat.ne_of_gt hN
        have hnot : ¬ N_k < N_k := Nat.lt_irrefl N_k
        simp only [hne, ↓reduceDIte, hnot, add_zero, f]
        field_simp [hVt ⟨N_k, Nat.lt_succ_self N_k⟩]
      · have hk0_pos : 0 < k.val := Nat.pos_of_ne_zero hk0
        have hkN_lt : k.val < N_k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) htop
        rw [shiftedDensityOp_int_k V Vtilde rho i hk0_pos hkN_lt]
        simp only [hk0, ↓reduceDIte, hkN_lt, f]
        field_simp [hVt k]
  rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_add_distrib]
  have h1 : ∑ k : Fin (N_k + 1),
      (if hk0 : k.val = 0 then (0 : ℝ) else f ⟨k.val - 1, by omega⟩ / 2) =
      ∑ r : Fin N_k, f r / 2 := by rw [Fin.sum_univ_succ]; simp [Fin.val_succ]
  have h2 : ∑ k : Fin (N_k + 1),
      (if hkN : k.val < N_k then f ⟨k.val, hkN⟩ / 2 else (0 : ℝ)) =
      ∑ r : Fin N_k, f r / 2 := by rw [Fin.sum_univ_castSucc]; simp [Fin.val_castSucc, Fin.is_lt]
  rw [h1, h2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun r _ => by dsimp only [f]; ring)

/-- Constant-field preservation for `shiftedDensityOp` when shifted volumes match the midpoint
vertical geometry and are nonzero. -/
theorem shiftedDensityOp_const {N_k : ℕ} (hN : 1 ≤ N_k) {V : ι → Fin N_k → ℝ}
    {Vtilde : ι → Fin (N_k + 1) → ℝ}
    (hVt0 : ∀ i, Vtilde i 0 = V i ⟨0, hN⟩ / 2)
    (hVtint : ∀ i (k : Fin (N_k + 1)), 0 < k.val → ∀ (hkN : k.val < N_k),
      Vtilde i k =
        (V i ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hkN⟩ + V i ⟨k.val, hkN⟩) / 2)
    (hVtN : ∀ i, Vtilde i ⟨N_k, Nat.lt_succ_self N_k⟩ =
      V i ⟨N_k - 1, Nat.sub_lt hN Nat.one_pos⟩ / 2)
    (hVt_ne : ∀ i k, Vtilde i k ≠ 0) (c : ℝ) :
    shiftedDensityOp V Vtilde (fun _ _ => c) = fun _ _ => c := by
  ext i k
  have hne : Vtilde i k ≠ 0 := hVt_ne i k
  by_cases hk0 : k.val = 0
  · have hk_eq : k = 0 := Fin.ext hk0
    rw [hk_eq, shiftedDensityOp_zero_k hN]; rw [hk_eq] at hne; rw [hVt0 i] at hne ⊢
    have hV0 : V i ⟨0, hN⟩ ≠ 0 := fun h => hne (by simp [h])
    field_simp [hV0]
  · by_cases htop : k.val = N_k
    · have hk_eq : k = ⟨N_k, Nat.lt_succ_self N_k⟩ := Fin.ext htop
      rw [hk_eq, shiftedDensityOp_last_k hN]; rw [hk_eq] at hne; rw [hVtN i] at hne ⊢
      have hVN : V i ⟨N_k - 1, Nat.sub_lt hN Nat.one_pos⟩ ≠ 0 := fun h => hne (by simp [h])
      field_simp [hVN]
    · have hk0_pos : 0 < k.val := Nat.pos_of_ne_zero hk0
      have hkN_lt : k.val < N_k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) htop
      rw [shiftedDensityOp_int_k V Vtilde _ i hk0_pos hkN_lt]
      rw [hVtint i k hk0_pos hkN_lt] at hne ⊢
      have hVs : V i ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hkN_lt⟩ +
          V i ⟨k.val, hkN_lt⟩ ≠ 0 := fun h => hne (by simp [h])
      field_simp [hVs]

/-- Nonnegativity of `shiftedDensityOp` for nonnegative volumes `V`, positive shifted volumes
`Vtilde`, and nonnegative primary density `rho`. -/
theorem shiftedDensityOp_nonneg {N_k : ℕ} {V : ι → Fin N_k → ℝ}
    {Vtilde : ι → Fin (N_k + 1) → ℝ} {rho : ι → Fin N_k → ℝ}
    (hV : ∀ i r, 0 ≤ V i r) (hVt : ∀ i k, 0 < Vtilde i k) (hrho : ∀ i r, 0 ≤ rho i r)
    (i : ι) (k : Fin (N_k + 1)) :
    0 ≤ shiftedDensityOp V Vtilde rho i k := by
  rw [shiftedDensityOp_apply]
  split_ifs
  · exact div_nonneg (mul_nonneg (hrho i _) (hV i _)) (by linarith [hVt i k])
  · exact le_rfl
  · exact div_nonneg (mul_nonneg (hrho i _) (hV i _)) (by linarith [hVt i k])
  · exact le_rfl
  · exact div_nonneg
      (add_nonneg (mul_nonneg (hrho i _) (hV i _)) (mul_nonneg (hrho i _) (hV i _)))
      (by linarith [hVt i k])

/-- Commutation of $\mathcal{Q}$ with horizontal density restriction $\mathcal{A}_\rho$
(Section 4.5, Eq. (41) at `main.tex:690-696`):
$\mathcal{Q}[\mathcal{A}_\rho[\widehat{\rho}]] = \mathcal{A}_\rho[\mathcal{Q}[\widehat{\rho}]]$
whenever coarse primary volumes `Vc`, coarse shifted volumes `VcTilde`, and fine shifted volumes
`VfTilde` are nonzero. -/
theorem shiftedDensityOp_comm_densityRestriction {N_j N_k : ℕ}
    (Vc : ι → Fin N_k → ℝ) (VcTilde : ι → Fin (N_k + 1) → ℝ)
    (Vf : ι → Fin N_k → Fin N_j → ℝ) (VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ)
    (hVc : ∀ i r, Vc i r ≠ 0) (hVcT : ∀ i k, VcTilde i k ≠ 0)
    (hVfT : ∀ i k j, VfTilde i k j ≠ 0) (rhoHat : ι → Fin N_k → Fin N_j → ℝ) :
    shiftedDensityOp Vc VcTilde (densityRestriction Vc Vf rhoHat) =
      densityRestriction VcTilde VfTilde
        (fun i k j =>
          shiftedDensityOp (fun ij r => Vf ij.1 r ij.2) (fun ij k' => VfTilde ij.1 k' ij.2)
            (fun ij r => rhoHat ij.1 r ij.2) (i, j) k) := by
  ext i k
  by_cases hk0 : k.val = 0
  · rw [(Fin.ext hk0 : k = 0)]
    by_cases hN : 0 < N_k
    · simp only [shiftedDensityOp_zero_k hN, densityRestriction_apply]
      have hterm (j : Fin N_j) :
          (rhoHat i ⟨0, hN⟩ j * Vf i ⟨0, hN⟩ j) / (2 * VfTilde i 0 j) * VfTilde i 0 j =
          (rhoHat i ⟨0, hN⟩ j * Vf i ⟨0, hN⟩ j) * (2 : ℝ)⁻¹ := by field_simp [hVfT i 0 j]
      rw [Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.sum_mul]
      field_simp [hVc i ⟨0, hN⟩, hVcT i 0]
    · have hN0 : N_k = 0 := by omega
      subst hN0; simp [shiftedDensityOp_apply, densityRestriction_apply]
  · by_cases htop : k.val = N_k
    · rw [(Fin.ext htop : k = ⟨N_k, Nat.lt_succ_self N_k⟩)]
      have hN : 0 < N_k := by omega
      simp only [shiftedDensityOp_last_k hN, densityRestriction_apply]
      have hterm (j : Fin N_j) :
          (rhoHat i ⟨N_k - 1, Nat.sub_lt hN Nat.one_pos⟩ j *
              Vf i ⟨N_k - 1, Nat.sub_lt hN Nat.one_pos⟩ j) /
              (2 * VfTilde i ⟨N_k, Nat.lt_succ_self N_k⟩ j) *
            VfTilde i ⟨N_k, Nat.lt_succ_self N_k⟩ j =
          (rhoHat i ⟨N_k - 1, Nat.sub_lt hN Nat.one_pos⟩ j *
              Vf i ⟨N_k - 1, Nat.sub_lt hN Nat.one_pos⟩ j) * (2 : ℝ)⁻¹ := by
        field_simp [hVfT i ⟨N_k, Nat.lt_succ_self N_k⟩ j]
      rw [Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.sum_mul]
      field_simp [hVc i ⟨N_k - 1, Nat.sub_lt hN Nat.one_pos⟩,
        hVcT i ⟨N_k, Nat.lt_succ_self N_k⟩]
    · have hk0_pos : 0 < k.val := Nat.pos_of_ne_zero hk0
      have hkN_lt : k.val < N_k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) htop
      rw [shiftedDensityOp_int_k Vc VcTilde _ i hk0_pos hkN_lt]
      simp only [densityRestriction_apply]
      have hterm (j : Fin N_j) :
          shiftedDensityOp (fun ij r => Vf ij.1 r ij.2) (fun ij k' => VfTilde ij.1 k' ij.2)
              (fun ij r => rhoHat ij.1 r ij.2) (i, j) k * VfTilde i k j =
            (rhoHat i ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hkN_lt⟩ j *
                Vf i ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hkN_lt⟩ j +
              rhoHat i ⟨k.val, hkN_lt⟩ j * Vf i ⟨k.val, hkN_lt⟩ j) * (2 : ℝ)⁻¹ := by
        rw [shiftedDensityOp_int_k _ _ _ (i, j) hk0_pos hkN_lt]; field_simp [hVfT i k j]
      rw [Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.sum_mul, Finset.sum_add_distrib]
      field_simp [hVc i ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hkN_lt⟩,
        hVc i ⟨k.val, hkN_lt⟩, hVcT i k]

/-- Commutation of $\mathcal{Q}$ with horizontal density identification $\mathcal{I}_\rho$
(Section 4.5, Eq. (41) at `main.tex:690-696`):
$\mathcal{Q}[\mathcal{I}_\rho[\rho]] = \mathcal{I}_\rho[\mathcal{Q}[\rho]]$ whenever fine
primary volumes `Vf` and coarse shifted volumes `VcTilde` are nonzero. -/
theorem shiftedDensityOp_comm_densityIdentification {N_j N_k : ℕ}
    (Vc : ι → Fin N_k → ℝ) (VcTilde : ι → Fin (N_k + 1) → ℝ)
    (Vf : ι → Fin N_k → Fin N_j → ℝ) (VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ)
    (hVf : ∀ i r j, Vf i r j ≠ 0) (hVcT : ∀ i k, VcTilde i k ≠ 0)
    (rho : ι → Fin N_k → ℝ) :
    (fun i k j =>
      shiftedDensityOp (fun ij r => Vf ij.1 r ij.2) (fun ij k' => VfTilde ij.1 k' ij.2)
        (fun ij r => densityIdentification N_j Vc Vf rho ij.1 r ij.2) (i, j) k) =
      densityIdentification N_j VcTilde VfTilde (shiftedDensityOp Vc VcTilde rho) := by
  ext i k j
  by_cases hNj : N_j = 0
  · subst hNj; exact Fin.elim0 j
  · have hNj_cast : (N_j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNj
    by_cases hk0 : k.val = 0
    · rw [(Fin.ext hk0 : k = 0)]
      by_cases hN : 0 < N_k
      · simp only [shiftedDensityOp_zero_k hN, densityIdentification_apply]
        by_cases hVfT0 : VfTilde i 0 j = 0
        · simp [hVfT0]
        · field_simp [hNj_cast, hVf i ⟨0, hN⟩ j, hVcT i 0, hVfT0]
      · have hN0 : N_k = 0 := by omega
        subst hN0; simp [shiftedDensityOp_apply, densityIdentification_apply]
    · by_cases htop : k.val = N_k
      · rw [(Fin.ext htop : k = ⟨N_k, Nat.lt_succ_self N_k⟩)]
        have hN : 0 < N_k := by omega
        simp only [shiftedDensityOp_last_k hN, densityIdentification_apply]
        by_cases hVfTN : VfTilde i ⟨N_k, Nat.lt_succ_self N_k⟩ j = 0
        · simp [hVfTN]
        · field_simp [hNj_cast, hVf i ⟨N_k - 1, Nat.sub_lt hN Nat.one_pos⟩ j,
            hVcT i ⟨N_k, Nat.lt_succ_self N_k⟩, hVfTN]
      · have hk0_pos : 0 < k.val := Nat.pos_of_ne_zero hk0
        have hkN_lt : k.val < N_k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) htop
        rw [shiftedDensityOp_int_k _ _ _ (i, j) hk0_pos hkN_lt]
        simp only [densityIdentification_apply,
          shiftedDensityOp_int_k Vc VcTilde _ i hk0_pos hkN_lt]
        by_cases hVfTk : VfTilde i k j = 0
        · simp [hVfTk]
        · field_simp [hNj_cast,
            hVf i ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hkN_lt⟩ j,
            hVf i ⟨k.val, hkN_lt⟩ j, hVcT i k, hVfTk]

/-- Vertical mixing-ratio shift operator $\mathcal{M} : \mathbb{V}_\theta \to
\widetilde{\mathbb{V}}_\rho$ (Section 4.5, Eq. (40) at `main.tex:675-683`). -/
noncomputable def shiftMixingRatioOp (N_k : ℕ) :
    (ι → Fin (N_k + 1) → ℝ) →ₗ[ℝ] (ι → Fin (N_k + 1) → ℝ) where
  toFun m i k :=
    if hN : 1 ≤ N_k then
      if k.val = 0 then 2⁻¹ * (m i ⟨0, Nat.succ_pos N_k⟩ + m i ⟨1, by omega⟩)
      else if k.val = N_k then
        2⁻¹ * (m i ⟨N_k - 1, by omega⟩ + m i ⟨N_k, Nat.lt_succ_self N_k⟩)
      else m i k
    else m i k
  map_add' m₁ m₂ := by ext i k; dsimp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c m := by
    ext i k; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

theorem shiftMixingRatioOp_def (N_k : ℕ) :
    (shiftMixingRatioOp (ι := ι) N_k :
      (ι → Fin (N_k + 1) → ℝ) → (ι → Fin (N_k + 1) → ℝ)) =
      fun m i k =>
        if hN : 1 ≤ N_k then
          if k.val = 0 then 2⁻¹ * (m i ⟨0, Nat.succ_pos N_k⟩ + m i ⟨1, by omega⟩)
          else if k.val = N_k then
            2⁻¹ * (m i ⟨N_k - 1, by omega⟩ + m i ⟨N_k, Nat.lt_succ_self N_k⟩)
          else m i k
        else m i k := by rfl

@[simp]
theorem shiftMixingRatioOp_apply (N_k : ℕ) (m : ι → Fin (N_k + 1) → ℝ) (i : ι)
    (k : Fin (N_k + 1)) :
    shiftMixingRatioOp N_k m i k =
      if hN : 1 ≤ N_k then
        if k.val = 0 then 2⁻¹ * (m i ⟨0, Nat.succ_pos N_k⟩ + m i ⟨1, by omega⟩)
        else if k.val = N_k then
          2⁻¹ * (m i ⟨N_k - 1, by omega⟩ + m i ⟨N_k, Nat.lt_succ_self N_k⟩)
        else m i k
      else m i k := by rw [shiftMixingRatioOp_def]

/-- Bottom-boundary evaluation of `shiftMixingRatioOp` when $1 \le N_k$:
$\mathcal{M}[m]|_i^0 = \frac{1}{2}(m|_i^0 + m|_i^1)$. -/
theorem shiftMixingRatioOp_zero_k {N_k : ℕ} (hN : 1 ≤ N_k) (m : ι → Fin (N_k + 1) → ℝ) (i : ι) :
    shiftMixingRatioOp N_k m i 0 = 2⁻¹ * (m i 0 + m i ⟨1, by omega⟩) := by
  simp [shiftMixingRatioOp_apply, hN]

/-- Top-boundary evaluation of `shiftMixingRatioOp` when $1 \le N_k$:
$\mathcal{M}[m]|_i^{N_k} = \frac{1}{2}(m|_i^{N_k - 1} + m|_i^{N_k})$. -/
theorem shiftMixingRatioOp_last_k {N_k : ℕ} (hN : 1 ≤ N_k) (m : ι → Fin (N_k + 1) → ℝ) (i : ι) :
    shiftMixingRatioOp N_k m i ⟨N_k, Nat.lt_succ_self N_k⟩ =
      2⁻¹ * (m i ⟨N_k - 1, by omega⟩ + m i ⟨N_k, Nat.lt_succ_self N_k⟩) := by
  have hne : N_k ≠ 0 := Nat.ne_of_gt hN
  simp [shiftMixingRatioOp_apply, hN, hne]

/-- Interior evaluation of `shiftMixingRatioOp`: for $0 < k < N_k$,
$\mathcal{M}[m]|_i^k = m|_i^k$. -/
theorem shiftMixingRatioOp_int_k {N_k : ℕ} (m : ι → Fin (N_k + 1) → ℝ) (i : ι)
    {k : Fin (N_k + 1)} (hk0 : 0 < k.val) (hkN : k.val < N_k) :
    shiftMixingRatioOp N_k m i k = m i k := by
  have h1 : 1 ≤ N_k := by omega
  simp [shiftMixingRatioOp_apply, h1, Nat.ne_of_gt hk0, Nat.ne_of_lt hkN]

/-- Inverse vertical mixing-ratio shift operator $\mathcal{M}^{-1} :
\widetilde{\mathbb{V}}_\rho \to \mathbb{V}_\theta$ (Section 4.5, lines 684–686),
recovering boundary values by linear extrapolation when $2 \le N_k$. -/
noncomputable def unShiftMixingRatioOp (N_k : ℕ) :
    (ι → Fin (N_k + 1) → ℝ) →ₗ[ℝ] (ι → Fin (N_k + 1) → ℝ) where
  toFun mt i k :=
    if hN : 2 ≤ N_k then
      if k.val = 0 then 2 * mt i ⟨0, Nat.succ_pos N_k⟩ - mt i ⟨1, by omega⟩
      else if k.val = N_k then
        2 * mt i ⟨N_k, Nat.lt_succ_self N_k⟩ - mt i ⟨N_k - 1, by omega⟩
      else mt i k
    else mt i k
  map_add' m₁ m₂ := by ext i k; dsimp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c m := by
    ext i k; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

theorem unShiftMixingRatioOp_def (N_k : ℕ) :
    (unShiftMixingRatioOp (ι := ι) N_k :
      (ι → Fin (N_k + 1) → ℝ) → (ι → Fin (N_k + 1) → ℝ)) =
      fun mt i k =>
        if hN : 2 ≤ N_k then
          if k.val = 0 then 2 * mt i ⟨0, Nat.succ_pos N_k⟩ - mt i ⟨1, by omega⟩
          else if k.val = N_k then
            2 * mt i ⟨N_k, Nat.lt_succ_self N_k⟩ - mt i ⟨N_k - 1, by omega⟩
          else mt i k
        else mt i k := by rfl

@[simp]
theorem unShiftMixingRatioOp_apply (N_k : ℕ) (mt : ι → Fin (N_k + 1) → ℝ) (i : ι)
    (k : Fin (N_k + 1)) :
    unShiftMixingRatioOp N_k mt i k =
      if hN : 2 ≤ N_k then
        if k.val = 0 then 2 * mt i ⟨0, Nat.succ_pos N_k⟩ - mt i ⟨1, by omega⟩
        else if k.val = N_k then
          2 * mt i ⟨N_k, Nat.lt_succ_self N_k⟩ - mt i ⟨N_k - 1, by omega⟩
        else mt i k
      else mt i k := by rw [unShiftMixingRatioOp_def]

/-- Bottom-boundary evaluation of `unShiftMixingRatioOp` when $2 \le N_k$:
$\mathcal{M}^{-1}[\widetilde{m}]|_i^0 = 2 \widetilde{m}|_i^0 - \widetilde{m}|_i^1$. -/
theorem unShiftMixingRatioOp_zero_k {N_k : ℕ} (hN : 2 ≤ N_k) (mt : ι → Fin (N_k + 1) → ℝ)
    (i : ι) :
    unShiftMixingRatioOp N_k mt i 0 = 2 * mt i 0 - mt i ⟨1, by omega⟩ := by
  simp [unShiftMixingRatioOp_apply, hN]

/-- Top-boundary evaluation of `unShiftMixingRatioOp` when $2 \le N_k$:
$\mathcal{M}^{-1}[\widetilde{m}]|_i^{N_k} = 2\widetilde{m}|_i^{N_k} - \widetilde{m}|_i^{N_k-1}$. -/
theorem unShiftMixingRatioOp_last_k {N_k : ℕ} (hN : 2 ≤ N_k) (mt : ι → Fin (N_k + 1) → ℝ)
    (i : ι) :
    unShiftMixingRatioOp N_k mt i ⟨N_k, Nat.lt_succ_self N_k⟩ =
      2 * mt i ⟨N_k, Nat.lt_succ_self N_k⟩ - mt i ⟨N_k - 1, by omega⟩ := by
  have hne : N_k ≠ 0 := by omega
  simp [unShiftMixingRatioOp_apply, hN, hne]

/-- Interior evaluation of `unShiftMixingRatioOp`: for $0 < k < N_k$,
$\mathcal{M}^{-1}[\widetilde{m}]|_i^k = \widetilde{m}|_i^k$. -/
theorem unShiftMixingRatioOp_int_k {N_k : ℕ} (mt : ι → Fin (N_k + 1) → ℝ) (i : ι)
    {k : Fin (N_k + 1)} (hk0 : 0 < k.val) (hkN : k.val < N_k) :
    unShiftMixingRatioOp N_k mt i k = mt i k := by
  simp [unShiftMixingRatioOp_apply, Nat.ne_of_gt hk0, Nat.ne_of_lt hkN]

/-- Constant-field preservation for `shiftMixingRatioOp` (Section 4.5, line 686). -/
theorem shiftMixingRatioOp_const (N_k : ℕ) (c : ℝ) :
    shiftMixingRatioOp N_k (fun (_ : ι) (_ : Fin (N_k + 1)) => c) = fun _ _ => c := by
  ext i k; simp only [shiftMixingRatioOp_apply]; split_ifs <;> ring

/-- Constant-field preservation for `unShiftMixingRatioOp` (Section 4.5, line 686). -/
theorem unShiftMixingRatioOp_const (N_k : ℕ) (c : ℝ) :
    unShiftMixingRatioOp N_k (fun (_ : ι) (_ : Fin (N_k + 1)) => c) = fun _ _ => c := by
  ext i k; simp only [unShiftMixingRatioOp_apply]; split_ifs <;> ring

/-- Nonnegativity of `shiftMixingRatioOp` on nonnegative fields. -/
theorem shiftMixingRatioOp_nonneg {N_k : ℕ} {m : ι → Fin (N_k + 1) → ℝ}
    (hm : ∀ i k, 0 ≤ m i k) (i : ι) (k : Fin (N_k + 1)) :
    0 ≤ shiftMixingRatioOp N_k m i k := by
  simp only [shiftMixingRatioOp_apply]
  split_ifs
  · linarith [hm i ⟨0, Nat.succ_pos N_k⟩, hm i ⟨1, by omega⟩]
  · linarith [hm i ⟨N_k - 1, by omega⟩, hm i ⟨N_k, Nat.lt_succ_self N_k⟩]
  · exact hm i k
  · exact hm i k

/-- Left inversion $\mathcal{M}^{-1}[\mathcal{M}[m]] = m$ for $2 \le N_k$
(Section 4.5, lines 684–686). -/
theorem unShiftMixingRatioOp_shiftMixingRatioOp {N_k : ℕ} (hN : 2 ≤ N_k)
    (m : ι → Fin (N_k + 1) → ℝ) :
    unShiftMixingRatioOp N_k (shiftMixingRatioOp N_k m) = m := by
  ext i k
  have h1 : 1 ≤ N_k := by omega
  by_cases hk0 : k.val = 0
  · rw [(Fin.ext hk0 : k = 0), unShiftMixingRatioOp_zero_k hN, shiftMixingRatioOp_zero_k h1,
      shiftMixingRatioOp_int_k _ i (by simp) (by simp; omega)]
    ring
  · by_cases htop : k.val = N_k
    · rw [(Fin.ext htop : k = ⟨N_k, Nat.lt_succ_self N_k⟩), unShiftMixingRatioOp_last_k hN,
        shiftMixingRatioOp_last_k h1,
        shiftMixingRatioOp_int_k _ i (by simp; omega) (by simp; omega)]
      ring
    · have hk0_pos : 0 < k.val := Nat.pos_of_ne_zero hk0
      have hkN_lt : k.val < N_k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) htop
      rw [unShiftMixingRatioOp_int_k _ i hk0_pos hkN_lt,
        shiftMixingRatioOp_int_k _ i hk0_pos hkN_lt]

/-- Right inversion $\mathcal{M}[\mathcal{M}^{-1}[\widetilde{m}]] = \widetilde{m}$ for
$2 \le N_k$ (Section 4.5, lines 684–686). -/
theorem shiftMixingRatioOp_unShiftMixingRatioOp {N_k : ℕ} (hN : 2 ≤ N_k)
    (mt : ι → Fin (N_k + 1) → ℝ) :
    shiftMixingRatioOp N_k (unShiftMixingRatioOp N_k mt) = mt := by
  ext i k
  have h1 : 1 ≤ N_k := by omega
  by_cases hk0 : k.val = 0
  · rw [(Fin.ext hk0 : k = 0), shiftMixingRatioOp_zero_k h1, unShiftMixingRatioOp_zero_k hN,
      unShiftMixingRatioOp_int_k _ i (by simp) (by simp; omega)]
    ring
  · by_cases htop : k.val = N_k
    · rw [(Fin.ext htop : k = ⟨N_k, Nat.lt_succ_self N_k⟩), shiftMixingRatioOp_last_k h1,
        unShiftMixingRatioOp_last_k hN,
        unShiftMixingRatioOp_int_k _ i (by simp; omega) (by simp; omega)]
      ring
    · have hk0_pos : 0 < k.val := Nat.pos_of_ne_zero hk0
      have hkN_lt : k.val < N_k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) htop
      rw [shiftMixingRatioOp_int_k _ i hk0_pos hkN_lt,
        unShiftMixingRatioOp_int_k _ i hk0_pos hkN_lt]

/-- Scaling commutation for `shiftMixingRatioOp`: a vertical weight `lam` constant across the
coupled boundary levels `0, 1` and `N_k - 1, N_k` pulls out of $\mathcal{M}$. -/
theorem shiftMixingRatioOp_mul_col {N_k : ℕ} (lam : ι → Fin (N_k + 1) → ℝ)
    (hlam0 : ∀ (hN : 1 ≤ N_k) i, lam i ⟨0, Nat.succ_pos N_k⟩ = lam i ⟨1, by omega⟩)
    (hlamN : ∀ (hN : 1 ≤ N_k) i,
      lam i ⟨N_k - 1, by omega⟩ = lam i ⟨N_k, Nat.lt_succ_self N_k⟩)
    (m : ι → Fin (N_k + 1) → ℝ) (i : ι) (k : Fin (N_k + 1)) :
    shiftMixingRatioOp N_k (fun i' k' => lam i' k' * m i' k') i k =
      lam i k * shiftMixingRatioOp N_k m i k := by
  simp only [shiftMixingRatioOp_apply]
  split_ifs with hN hk0 htop
  · rw [(Fin.ext hk0 : k = ⟨0, Nat.succ_pos N_k⟩), hlam0 hN i]; ring
  · rw [(Fin.ext htop : k = ⟨N_k, Nat.lt_succ_self N_k⟩), ← hlamN hN i]; ring
  · rfl
  · rfl

/-- Scaling commutation for `unShiftMixingRatioOp`: a vertical weight `lam` constant across the
coupled boundary levels `0, 1` and `N_k - 1, N_k` pulls out of $\mathcal{M}^{-1}$. -/
theorem unShiftMixingRatioOp_mul_col {N_k : ℕ} (lam : ι → Fin (N_k + 1) → ℝ)
    (hlam0 : ∀ (hN : 2 ≤ N_k) i, lam i ⟨0, Nat.succ_pos N_k⟩ = lam i ⟨1, by omega⟩)
    (hlamN : ∀ (hN : 2 ≤ N_k) i,
      lam i ⟨N_k - 1, by omega⟩ = lam i ⟨N_k, Nat.lt_succ_self N_k⟩)
    (mt : ι → Fin (N_k + 1) → ℝ) (i : ι) (k : Fin (N_k + 1)) :
    unShiftMixingRatioOp N_k (fun i' k' => lam i' k' * mt i' k') i k =
      lam i k * unShiftMixingRatioOp N_k mt i k := by
  simp only [unShiftMixingRatioOp_apply]
  split_ifs with hN hk0 htop
  · rw [(Fin.ext hk0 : k = ⟨0, Nat.succ_pos N_k⟩), hlam0 hN i]; ring
  · rw [(Fin.ext htop : k = ⟨N_k, Nat.lt_succ_self N_k⟩), ← hlamN hN i]; ring
  · rfl
  · rfl

/-- Evaluating `shiftMixingRatioOp` on a product-indexed fine-mesh field
`ι × κ → Fin (N_k + 1) → ℝ` at `(i, j)` coincides with applying `shiftMixingRatioOp` to the
single-subcell slice at `j`. -/
theorem shiftMixingRatioOp_comp_prod_eq {κ : Type*} {N_k : ℕ}
    (f : ι → Fin (N_k + 1) → κ → ℝ) (i : ι) (j : κ) (k : Fin (N_k + 1)) :
    shiftMixingRatioOp N_k (fun (ij : ι × κ) r => f ij.1 r ij.2) (i, j) k =
      shiftMixingRatioOp N_k (fun i' r => f i' r j) i k := by
  simp only [shiftMixingRatioOp_apply]

/-- Evaluating `unShiftMixingRatioOp` on a product-indexed fine-mesh field
`ι × κ → Fin (N_k + 1) → ℝ` at `(i, j)` coincides with applying `unShiftMixingRatioOp` to the
single-subcell slice at `j`. -/
theorem unShiftMixingRatioOp_comp_prod_eq {κ : Type*} {N_k : ℕ}
    (f : ι → Fin (N_k + 1) → κ → ℝ) (i : ι) (j : κ) (k : Fin (N_k + 1)) :
    unShiftMixingRatioOp N_k (fun (ij : ι × κ) r => f ij.1 r ij.2) (i, j) k =
      unShiftMixingRatioOp N_k (fun i' r => f i' r j) i k := by
  simp only [unShiftMixingRatioOp_apply]

end ShiftedMeshOperators

end Papers.arxiv_2310_01255
