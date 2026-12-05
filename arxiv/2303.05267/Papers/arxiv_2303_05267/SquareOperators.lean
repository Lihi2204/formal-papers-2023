module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Zhao, Yu-Chun Wu, Guo-Ping Guo,
   "Quantum memory error correction computation based on Chamon model", arXiv:2303.05267 (v1),
   https://arxiv.org/abs/2303.05267. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05267.LogicalQubits

/-!
# Square Logical Operators and Corollaries 1–3

This module formalizes Section 3.2 of Zhao, Wu, and Guo (`arXiv:2303.05267v1`), proved under
standard Lean axioms.

## Main definitions and results
- `paperMu`, `paperNu`, `repairedMu`, `repairedNu`, `chamonGcd`: literal and repaired square
  orientations and the lattice greatest common divisor
  $\alpha = \gcd(\alpha_x, \alpha_y, \alpha_z)$.
- `sqXSingleVec`, `sqZSingleVec`, `tiledSqXVec`, `tiledSqZVec`, `eqSquareXVec`, `eqSquareZVec`,
  `squareXVec`, `squareZVec`, `eqSquareXOp`, `eqSquareZOp`, `squareXOp`, `squareZOp`: single and
  tiled square logical operators.
- `example_333_sqX`: weight-9 commuting square operator at `(3, 3, 3)`.
- `lemma1_literal_signs_counterexample`: counterexample refuting the literal signs
  `paperMu`, `paperNu` at `(3, 3, 3)`.
- `lemma1_equal_dims_logicalQubits`: Lemma 1 for $\alpha_x = \alpha_y = \alpha_z = \alpha$.
- `theorem2_general_logicalQubits`: Theorem 2 (repaired with `Odd (αy / chamonGcd αx αy αz)`).
- `theorem2_even_betaY_counterexample`: counterexample at `(6, 4, 10)` when $\beta_y$ is
  even.
- `corollary1_rigidChain_X`, `corollary1_rigidChain_Z`: Corollary 1 (rigid diagonal chain logical
  operators of weights $2\beta_y\beta_z\alpha$ and $2\beta_y\beta_x\alpha$).
- `corollary2_adjacent4_tiledSqX`, `corollary2_adjacent4_tiledSqZ`,
  `corollary2_adjacent4_sqX_equal`, `corollary2_adjacent4_sqZ_equal`,
  `corollary2_untiled_counterexample`: Corollary 2 (adjacent-four square relations and untiled
  counterexample at `(2, 3, 5)`).
- `corollary3_halfPlane_eq_sum_squareX`, `corollary3_halfPlane_eq_sum_squareZ`,
  `corollary3_halfPlane_eq_prod_square`: Corollary 3 (half-plane operators as products of square
  logical operators).
-/

namespace Papers.arxiv_2303_05267

open _root_.Matrix QuantumCode

public section

/-! ### Common arithmetic and telescoping helpers -/

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide

private lemma nsmul_chamonSite {αx αy αz : ℕ} (k : ℕ) (p : ChamonSite αx αy αz) :
    k • p = ((k : ZMod (2 * αx)) * p.1, (k : ZMod (2 * αy)) * p.2.1,
      (k : ZMod (2 * αz)) * p.2.2) := by
  rcases p with ⟨x, y, z⟩; ext <;> simp [nsmul_eq_mul]

private lemma zsmul_chamonSite {αx αy αz : ℕ} (k : ℤ) (p : ChamonSite αx αy αz) :
    k • p = ((k : ZMod (2 * αx)) * p.1, (k : ZMod (2 * αy)) * p.2.1,
      (k : ZMod (2 * αz)) * p.2.2) := by
  rcases p with ⟨x, y, z⟩; ext <;> simp [zsmul_eq_mul]

private lemma ite_zmod2_congr {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (if P then (1 : ZMod 2) else 0) = if Q then 1 else 0 := by
  by_cases hp : P
  · simp [hp, h.mp hp]
  · simp [hp, mt h.mpr hp]

private lemma sum_fin_telescope_zmod2 (n : ℕ) (f : ℕ → ZMod 2) :
    (∑ k : Fin n, (f k.val + f (k.val + 1))) = f 0 + f n := by
  induction n with
  | zero => simp [zmod2_add_self]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, add_assoc, ← add_assoc (f m), zmod2_add_self, zero_add]

private lemma sum_fin_2d_telescope_zmod2 {αx αy αz : ℕ} (α : ℕ)
    (g v₁ v₂ : ChamonSite αx αy αz) (f : ChamonSite αx αy αz → ZMod 2) :
    (∑ l : Fin α, ∑ l' : Fin α,
      (f (g + l.val • v₁ + l'.val • v₂) +
       f (g + l.val • v₁ + l'.val • v₂ + v₁) +
       f (g + l.val • v₁ + l'.val • v₂ + v₂) +
       f (g + l.val • v₁ + l'.val • v₂ + v₁ + v₂))) =
      f g + f (g + α • v₁) + f (g + α • v₂) + f (g + α • v₁ + α • v₂) := by
  have hinner : ∀ l : Fin α,
      (∑ l' : Fin α,
        (f (g + l.val • v₁ + l'.val • v₂) +
         f (g + l.val • v₁ + l'.val • v₂ + v₁) +
         f (g + l.val • v₁ + l'.val • v₂ + v₂) +
         f (g + l.val • v₁ + l'.val • v₂ + v₁ + v₂))) =
        (f (g + l.val • v₁) + f (g + (l.val + 1) • v₁)) +
        (f (g + l.val • v₁ + α • v₂) + f (g + (l.val + 1) • v₁ + α • v₂)) := by
    intro l
    have hrew : ∀ l' : Fin α,
        f (g + l.val • v₁ + l'.val • v₂) + f (g + l.val • v₁ + l'.val • v₂ + v₁) +
        f (g + l.val • v₁ + l'.val • v₂ + v₂) + f (g + l.val • v₁ + l'.val • v₂ + v₁ + v₂) =
        ((f (g + l.val • v₁ + l'.val • v₂) + f (g + l.val • v₁ + (l'.val + 1) • v₂)) +
         (f (g + (l.val + 1) • v₁ + l'.val • v₂) +
          f (g + (l.val + 1) • v₁ + (l'.val + 1) • v₂))) := by
      intro l'
      have h1 : g + l.val • v₁ + (l'.val + 1) • v₂ = g + l.val • v₁ + l'.val • v₂ + v₂ := by
        rw [add_nsmul, one_nsmul]; abel
      have h2 : g + (l.val + 1) • v₁ + l'.val • v₂ = g + l.val • v₁ + l'.val • v₂ + v₁ := by
        rw [add_nsmul, one_nsmul]; abel
      have h3 : g + (l.val + 1) • v₁ + (l'.val + 1) • v₂ =
          g + l.val • v₁ + l'.val • v₂ + v₁ + v₂ := by
        rw [add_nsmul, add_nsmul, one_nsmul, one_nsmul]; abel
      rw [h1, h2, h3]; ring
    simp_rw [hrew]
    rw [Finset.sum_add_distrib,
      sum_fin_telescope_zmod2 α (fun k => f (g + l.val • v₁ + k • v₂)),
      sum_fin_telescope_zmod2 α (fun k => f (g + (l.val + 1) • v₁ + k • v₂))]
    simp only [zero_nsmul, add_zero]; ring
  simp_rw [hinner]
  rw [Finset.sum_add_distrib,
    sum_fin_telescope_zmod2 α (fun k => f (g + k • v₁)),
    sum_fin_telescope_zmod2 α (fun k => f (g + k • v₁ + α • v₂))]
  simp only [zero_nsmul, add_zero]; ring

private def finSuccEquiv (β : ℕ) [NeZero β] : Fin β ≃ Fin β where
  toFun k := ⟨(k.val + 1) % β, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne β))⟩
  invFun k := ⟨(k.val + β - 1) % β, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne β))⟩
  left_inv k := Fin.ext (by
    dsimp only
    have hpos : 0 < β := Nat.pos_of_ne_zero (NeZero.ne β)
    by_cases hk : k.val + 1 < β
    · rw [Nat.mod_eq_of_lt hk]
      have h1 : k.val + 1 + β - 1 = β + k.val := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt k.isLt]
    · have hk' : k.val + 1 = β := by omega
      rw [hk', Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : β - 1 < β)]
      omega)
  right_inv k := Fin.ext (by
    dsimp only
    have hpos : 0 < β := Nat.pos_of_ne_zero (NeZero.ne β)
    by_cases hk : k.val = 0
    · rw [hk, zero_add, Nat.mod_eq_of_lt (by omega : β - 1 < β)]
      have h1 : β - 1 + 1 = β := by omega
      rw [h1, Nat.mod_self]
    · have h1 : k.val + β - 1 = β + (k.val - 1) := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : k.val - 1 < β)]
      have h2 : k.val - 1 + 1 = k.val := by omega
      rw [h2, Nat.mod_eq_of_lt k.isLt])

private lemma sum_fin_shift_zmod_mul {α β m : ℕ} [NeZero β] (h : β * α = m)
    (c : ℤ) (hc : c = 1 ∨ c = -1) (F : ZMod (2 * m) → ZMod 2) (b : ZMod (2 * m)) :
    (∑ k : Fin β, F (b + ((2 * k.val * α : ℕ) : ZMod (2 * m)) +
        ((2 * c * α : ℤ) : ZMod (2 * m)))) =
      ∑ k : Fin β, F (b + ((2 * k.val * α : ℕ) : ZMod (2 * m))) := by
  have h2m : ((2 * β * α : ℕ) : ZMod (2 * m)) = 0 := by
    have : 2 * β * α = 2 * m := by rw [mul_assoc, h]
    rw [this, ZMod.natCast_self]
  have hpos : 0 < β := Nat.pos_of_ne_zero (NeZero.ne β)
  rcases hc with rfl | rfl
  · rw [← Equiv.sum_comp (finSuccEquiv β) (fun k => F (b + ((2 * k.val * α : ℕ) : ZMod (2 * m))))]
    refine Finset.sum_congr rfl fun k _ => congrArg F ?_
    simp only [finSuccEquiv, Equiv.coe_fn_mk]
    by_cases hk : k.val + 1 < β
    · rw [Nat.mod_eq_of_lt hk]; push_cast; ring
    · have hk' : k.val + 1 = β := by omega
      rw [hk', Nat.mod_self]
      have hsum : 2 * k.val * α + 2 * α = 2 * β * α := by
        calc 2 * k.val * α + 2 * α = 2 * (k.val + 1) * α := by ring
          _ = 2 * β * α := by rw [hk']
      have hcast := congrArg (fun t : ℕ => (t : ZMod (2 * m))) hsum
      rw [h2m] at hcast
      push_cast at hcast ⊢
      linear_combination hcast
  · rw [← Equiv.sum_comp (finSuccEquiv β).symm
      (fun k => F (b + ((2 * k.val * α : ℕ) : ZMod (2 * m))))]
    refine Finset.sum_congr rfl fun k _ => congrArg F ?_
    simp only [finSuccEquiv, Equiv.coe_fn_symm_mk]
    by_cases hk : k.val = 0
    · rw [hk, zero_add, Nat.mod_eq_of_lt (by omega : β - 1 < β)]
      have hsum : 2 * (β - 1) * α + 2 * α = 2 * β * α := by
        calc 2 * (β - 1) * α + 2 * α = 2 * ((β - 1) + 1) * α := by ring
          _ = 2 * β * α := by rw [Nat.sub_add_cancel hpos]
      have hcast := congrArg (fun t : ℕ => (t : ZMod (2 * m))) hsum
      rw [h2m] at hcast
      push_cast at hcast ⊢
      linear_combination -hcast
    · have h1 : k.val + β - 1 = β + (k.val - 1) := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : k.val - 1 < β)]
      have hsum : 2 * (k.val - 1) * α + 2 * α = 2 * k.val * α := by
        calc 2 * (k.val - 1) * α + 2 * α = 2 * ((k.val - 1) + 1) * α := by ring
          _ = 2 * k.val * α := by rw [Nat.sub_add_cancel (by omega)]
      have hcast := congrArg (fun t : ℕ => (t : ZMod (2 * m))) hsum
      push_cast at hcast ⊢
      linear_combination -hcast

/-! ### Section 3: Square logical operators, Lemma 1, and Theorem 2 -/

/-- Greatest common divisor $\alpha = \gcd(\alpha_x, \alpha_y, \alpha_z)$ of the Chamon lattice
dimensions. -/
def chamonGcd (αx αy αz : ℕ) : ℕ :=
  Nat.gcd (Nat.gcd αx αy) αz

theorem chamonGcd_def (αx αy αz : ℕ) :
    chamonGcd αx αy αz = Nat.gcd (Nat.gcd αx αy) αz := by rfl

theorem chamonGcd_self (α : ℕ) : chamonGcd α α α = α := by
  simp [chamonGcd]

theorem chamonGcd_pos (αx αy αz : ℕ) [NeZero αx] : 0 < chamonGcd αx αy αz :=
  Nat.pos_of_ne_zero fun h => by
    rw [chamonGcd, Nat.gcd_eq_zero_iff, Nat.gcd_eq_zero_iff] at h
    exact NeZero.ne αx h.1.1

theorem chamonGcd_dvd_x (αx αy αz : ℕ) : chamonGcd αx αy αz ∣ αx :=
  dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)

theorem chamonGcd_dvd_y (αx αy αz : ℕ) : chamonGcd αx αy αz ∣ αy :=
  dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)

theorem chamonGcd_dvd_z (αx αy αz : ℕ) : chamonGcd αx αy αz ∣ αz :=
  Nat.gcd_dvd_right _ _

theorem div_chamonGcd_mul_x (αx αy αz : ℕ) :
    (αx / chamonGcd αx αy αz) * chamonGcd αx αy αz = αx :=
  Nat.div_mul_cancel (chamonGcd_dvd_x αx αy αz)

theorem div_chamonGcd_mul_y (αx αy αz : ℕ) :
    (αy / chamonGcd αx αy αz) * chamonGcd αx αy αz = αy :=
  Nat.div_mul_cancel (chamonGcd_dvd_y αx αy αz)

theorem div_chamonGcd_mul_z (αx αy αz : ℕ) :
    (αz / chamonGcd αx αy αz) * chamonGcd αx αy αz = αz :=
  Nat.div_mul_cancel (chamonGcd_dvd_z αx αy αz)

private lemma div_chamonGcd_neZero {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz] :
    NeZero (αx / chamonGcd αx αy αz) ∧ NeZero (αy / chamonGcd αx αy αz) ∧
      NeZero (αz / chamonGcd αx αy αz) := by
  refine ⟨⟨fun h => ?_⟩, ⟨fun h => ?_⟩, ⟨fun h => ?_⟩⟩
  · have := div_chamonGcd_mul_x αx αy αz; rw [h, zero_mul] at this
    exact NeZero.ne αx this.symm
  · have := div_chamonGcd_mul_y αx αy αz; rw [h, zero_mul] at this
    exact NeZero.ne αy this.symm
  · have := div_chamonGcd_mul_z αx αy αz; rw [h, zero_mul] at this
    exact NeZero.ne αz this.symm

/-- Literal orientation signs $\mu_{ij} = (-1)^{\lfloor i/2 \rfloor}$ from the source paper. -/
def paperMu : Fin 4 → ℤ
  | 0 => 1
  | 1 => 1
  | 2 => -1
  | 3 => -1

/-- Literal orientation signs $\nu_{ij} = (-1)^{\lceil i/2 \rceil \bmod 2}$ from the paper. -/
def paperNu : Fin 4 → ℤ
  | 0 => 1
  | 1 => -1
  | 2 => -1
  | 3 => 1

/-- Repaired orientation signs $\mu_i^{\mathrm{rep}} = -\mu_i$ making all cross-pair squares
disjoint. -/
def repairedMu (i : Fin 4) : ℤ := -paperMu i

/-- Repaired orientation signs $\nu_i^{\mathrm{rep}} = -\nu_i$ making all cross-pair squares
disjoint. -/
def repairedNu (i : Fin 4) : ℤ := -paperNu i

theorem repairedMu_def (i : Fin 4) : repairedMu i = -paperMu i := by rfl
theorem repairedNu_def (i : Fin 4) : repairedNu i = -paperNu i := by rfl

@[simp] theorem paperMu_zero : paperMu 0 = 1 := by rfl
@[simp] theorem paperMu_one : paperMu 1 = 1 := by rfl
@[simp] theorem paperMu_two : paperMu 2 = -1 := by rfl
@[simp] theorem paperMu_three : paperMu 3 = -1 := by rfl

@[simp] theorem paperNu_zero : paperNu 0 = 1 := by rfl
@[simp] theorem paperNu_one : paperNu 1 = -1 := by rfl
@[simp] theorem paperNu_two : paperNu 2 = -1 := by rfl
@[simp] theorem paperNu_three : paperNu 3 = 1 := by rfl

@[simp] theorem repairedMu_zero : repairedMu 0 = -1 := by rfl
@[simp] theorem repairedMu_one : repairedMu 1 = -1 := by rfl
@[simp] theorem repairedMu_two : repairedMu 2 = 1 := by rfl
@[simp] theorem repairedMu_three : repairedMu 3 = 1 := by rfl

@[simp] theorem repairedNu_zero : repairedNu 0 = -1 := by rfl
@[simp] theorem repairedNu_one : repairedNu 1 = 1 := by rfl
@[simp] theorem repairedNu_two : repairedNu 2 = 1 := by rfl
@[simp] theorem repairedNu_three : repairedNu 3 = -1 := by rfl

theorem repairedMu_pm_one (i : Fin 4) : repairedMu i = 1 ∨ repairedMu i = -1 := by
  fin_cases i <;> simp [repairedMu, paperMu]

theorem repairedNu_pm_one (i : Fin 4) : repairedNu i = 1 ∨ repairedNu i = -1 := by
  fin_cases i <;> simp [repairedNu, paperNu]

/-- Single-square $X$-indicator vector supported on the $\alpha \times \alpha$ tilted square
anchored at $g$ with orientation $\mu \in \{1, -1\}$. -/
def sqXSingleVec {αx αy αz : ℕ} (g : ChamonSite αx αy αz) (μ : ℤ) (α : ℕ)
    (d : ChamonData αx αy αz) : ZMod 2 :=
  ∑ l : Fin α, ∑ l' : Fin α,
    siteInd (g + l.val • (μ • ezPlus + eyPlus) + l'.val • (μ • ezPlus + eyMinus)) d

/-- Single-square $Z$-indicator vector supported on the $\alpha \times \alpha$ tilted square
anchored at $g$ with orientation $\nu \in \{1, -1\}$. -/
def sqZSingleVec {αx αy αz : ℕ} (g : ChamonSite αx αy αz) (ν : ℤ) (α : ℕ)
    (d : ChamonData αx αy αz) : ZMod 2 :=
  ∑ l : Fin α, ∑ l' : Fin α,
    siteInd (g + l.val • (ν • exPlus + eyPlus) + l'.val • (ν • exPlus + eyMinus)) d

theorem sqXSingleVec_apply {αx αy αz : ℕ} (g : ChamonSite αx αy αz) (μ : ℤ) (α : ℕ)
    (d : ChamonData αx αy αz) :
    sqXSingleVec g μ α d =
      ∑ l : Fin α, ∑ l' : Fin α,
        siteInd (g + l.val • (μ • ezPlus + eyPlus) + l'.val • (μ • ezPlus + eyMinus)) d := by rfl

theorem sqZSingleVec_apply {αx αy αz : ℕ} (g : ChamonSite αx αy αz) (ν : ℤ) (α : ℕ)
    (d : ChamonData αx αy αz) :
    sqZSingleVec g ν α d =
      ∑ l : Fin α, ∑ l' : Fin α,
        siteInd (g + l.val • (ν • exPlus + eyPlus) + l'.val • (ν • exPlus + eyMinus)) d := by rfl

/-- Tiled square $X$-indicator vector tiling $\beta_y \times \beta_z$ copies of `sqXSingleVec`
along $2\alpha e_y^+$ and $2\alpha e_z^+$. -/
def tiledSqXVec {αx αy αz : ℕ} (g : ChamonSite αx αy αz) (μ : ℤ) (α βy βz : ℕ)
    (d : ChamonData αx αy αz) : ZMod 2 :=
  ∑ ky : Fin βy, ∑ kz : Fin βz,
    sqXSingleVec (g + (2 * ky.val * α) • eyPlus + (2 * kz.val * α) • ezPlus) μ α d

/-- Tiled square $Z$-indicator vector tiling $\beta_y \times \beta_x$ copies of `sqZSingleVec`
along $2\alpha e_y^+$ and $2\alpha e_x^+$. -/
def tiledSqZVec {αx αy αz : ℕ} (g : ChamonSite αx αy αz) (ν : ℤ) (α βy βx : ℕ)
    (d : ChamonData αx αy αz) : ZMod 2 :=
  ∑ ky : Fin βy, ∑ kx : Fin βx,
    sqZSingleVec (g + (2 * ky.val * α) • eyPlus + (2 * kx.val * α) • exPlus) ν α d

theorem tiledSqXVec_apply {αx αy αz : ℕ} (g : ChamonSite αx αy αz) (μ : ℤ) (α βy βz : ℕ)
    (d : ChamonData αx αy αz) :
    tiledSqXVec g μ α βy βz d =
      ∑ ky : Fin βy, ∑ kz : Fin βz,
        sqXSingleVec (g + (2 * ky.val * α) • eyPlus + (2 * kz.val * α) • ezPlus) μ α d := by rfl

theorem tiledSqZVec_apply {αx αy αz : ℕ} (g : ChamonSite αx αy αz) (ν : ℤ) (α βy βx : ℕ)
    (d : ChamonData αx αy αz) :
    tiledSqZVec g ν α βy βx d =
      ∑ ky : Fin βy, ∑ kx : Fin βx,
        sqZSingleVec (g + (2 * ky.val * α) • eyPlus + (2 * kx.val * α) • exPlus) ν α d := by rfl

theorem tiledSqXVec_one_one {αx αy αz : ℕ} (g : ChamonSite αx αy αz) (μ : ℤ) (α : ℕ) :
    tiledSqXVec g μ α 1 1 = sqXSingleVec g μ α := by
  funext d; simp [tiledSqXVec_apply]

theorem tiledSqZVec_one_one {αx αy αz : ℕ} (g : ChamonSite αx αy αz) (ν : ℤ) (α : ℕ) :
    tiledSqZVec g ν α 1 1 = sqZSingleVec g ν α := by
  funext d; simp [tiledSqZVec_apply]

/-- Equal-dimension square logical $X$ indicator vector for $\alpha_x=\alpha_y=\alpha_z=\alpha$. -/
def eqSquareXVec {α : ℕ} (p : Fin 4 × Fin α) : ChamonData α α α → ZMod 2 :=
  sqXSingleVec (baseGen α α α p.1 + (2 * p.2.val) • eyPlus) (repairedMu p.1) α

/-- Equal-dimension square logical $Z$ indicator vector for $\alpha_x=\alpha_y=\alpha_z=\alpha$. -/
def eqSquareZVec {α : ℕ} (p : Fin 4 × Fin α) : ChamonData α α α → ZMod 2 :=
  sqZSingleVec (baseGen α α α p.1 + (2 * p.2.val) • eyPlus) (repairedNu p.1) α

/-- Equal-dimension square logical $X$ Pauli operator. -/
noncomputable def eqSquareXOp {α : ℕ} [NeZero α] (p : Fin 4 × Fin α) :
    Matrix.pauliGroup (ChamonData α α α) :=
  pauliXUnitary (eqSquareXVec p)

/-- Equal-dimension square logical $Z$ Pauli operator. -/
noncomputable def eqSquareZOp {α : ℕ} [NeZero α] (p : Fin 4 × Fin α) :
    Matrix.pauliGroup (ChamonData α α α) :=
  pauliZUnitary (eqSquareZVec p)

/-- General tiled square logical $X$ indicator vector on `ChamonData αx αy αz`. -/
def squareXVec {αx αy αz : ℕ} (p : Fin 4 × Fin (chamonGcd αx αy αz)) :
    ChamonData αx αy αz → ZMod 2 :=
  let α := chamonGcd αx αy αz
  tiledSqXVec (baseGen αx αy αz p.1 + (2 * p.2.val) • eyPlus)
    (repairedMu p.1) α (αy / α) (αz / α)

/-- General tiled square logical $Z$ indicator vector on `ChamonData αx αy αz`. -/
def squareZVec {αx αy αz : ℕ} (p : Fin 4 × Fin (chamonGcd αx αy αz)) :
    ChamonData αx αy αz → ZMod 2 :=
  let α := chamonGcd αx αy αz
  tiledSqZVec (baseGen αx αy αz p.1 + (2 * p.2.val) • eyPlus)
    (repairedNu p.1) α (αy / α) (αx / α)

/-- General tiled square logical $X$ Pauli operator $X_{Li}^j$. -/
noncomputable def squareXOp {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (p : Fin 4 × Fin (chamonGcd αx αy αz)) : Matrix.pauliGroup (ChamonData αx αy αz) :=
  pauliXUnitary (squareXVec p)

/-- General tiled square logical $Z$ Pauli operator $Z_{Li}^j$. -/
noncomputable def squareZOp {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (p : Fin 4 × Fin (chamonGcd αx αy αz)) : Matrix.pauliGroup (ChamonData αx αy αz) :=
  pauliZUnitary (squareZVec p)

theorem eqSquareXVec_def {α : ℕ} (p : Fin 4 × Fin α) :
    eqSquareXVec p =
      sqXSingleVec (baseGen α α α p.1 + (2 * p.2.val) • eyPlus) (repairedMu p.1) α := by rfl

theorem eqSquareZVec_def {α : ℕ} (p : Fin 4 × Fin α) :
    eqSquareZVec p =
      sqZSingleVec (baseGen α α α p.1 + (2 * p.2.val) • eyPlus) (repairedNu p.1) α := by rfl

theorem squareXVec_def {αx αy αz : ℕ} (p : Fin 4 × Fin (chamonGcd αx αy αz)) :
    squareXVec (αx := αx) (αy := αy) (αz := αz) p =
      tiledSqXVec (baseGen αx αy αz p.1 + (2 * p.2.val) • eyPlus)
        (repairedMu p.1) (chamonGcd αx αy αz)
        (αy / chamonGcd αx αy αz) (αz / chamonGcd αx αy αz) := by rfl

theorem squareZVec_def {αx αy αz : ℕ} (p : Fin 4 × Fin (chamonGcd αx αy αz)) :
    squareZVec (αx := αx) (αy := αy) (αz := αz) p =
      tiledSqZVec (baseGen αx αy αz p.1 + (2 * p.2.val) • eyPlus)
        (repairedNu p.1) (chamonGcd αx αy αz)
        (αy / chamonGcd αx αy αz) (αx / chamonGcd αx αy αz) := by rfl

theorem squareXOp_def {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (p : Fin 4 × Fin (chamonGcd αx αy αz)) :
    squareXOp (αx := αx) (αy := αy) (αz := αz) p = pauliXUnitary (squareXVec p) := by rfl

theorem squareZOp_def {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (p : Fin 4 × Fin (chamonGcd αx αy αz)) :
    squareZOp (αx := αx) (αy := αy) (αz := αz) p = pauliZUnitary (squareZVec p) := by rfl

/-! ### Four-neighbor cancellation and stabilizer commutation for tiled squares -/

private lemma tiledSqXVec_four_sum_eq_zero {αx αy αz α βy βz : ℕ}
    [NeZero βy] [NeZero βz] (hαy : βy * α = αy) (hαz : βz * α = αz)
    (g : ChamonSite αx αy αz) (μ : ℤ) (hμ : μ = 1 ∨ μ = -1)
    (d : ChamonData αx αy αz) :
    tiledSqXVec (g + eyPlus) μ α βy βz d + tiledSqXVec (g + eyMinus) μ α βy βz d +
      tiledSqXVec (g + ezPlus) μ α βy βz d + tiledSqXVec (g + ezMinus) μ α βy βz d = 0 := by
  let v₁ : ChamonSite αx αy αz := μ • ezPlus + eyPlus
  let v₂ : ChamonSite αx αy αz := μ • ezPlus + eyMinus
  let p₀ : ChamonSite αx αy αz := g + (-μ) • ezPlus
  have hstep : ∀ (q : ChamonSite αx αy αz),
      sqXSingleVec (q + eyPlus) μ α d + sqXSingleVec (q + eyMinus) μ α d +
        sqXSingleVec (q + ezPlus) μ α d + sqXSingleVec (q + ezMinus) μ α d =
      siteInd (q + (-μ) • ezPlus) d + siteInd (q + (-μ) • ezPlus + α • v₁) d +
        siteInd (q + (-μ) • ezPlus + α • v₂) d +
        siteInd (q + (-μ) • ezPlus + α • v₁ + α • v₂) d := by
    intro q
    simp only [sqXSingleVec_apply]
    simp_rw [← Finset.sum_add_distrib]
    have hq1 : q + (-μ) • ezPlus + v₁ = q + eyPlus := by
      simp only [v₁]; rw [neg_smul]; abel
    have hq2 : q + (-μ) • ezPlus + v₂ = q + eyMinus := by
      simp only [v₂]; rw [neg_smul]; abel
    have hq3 : q + (-μ) • ezPlus + v₁ + v₂ = q + μ • ezPlus := by
      have hey : (eyPlus : ChamonSite αx αy αz) + eyMinus = 0 := by
        ext <;> simp [eyPlus_def, eyMinus_def]
      calc q + (-μ) • ezPlus + v₁ + v₂
          = q + ((-μ) • ezPlus + μ • ezPlus) + μ • ezPlus + (eyPlus + eyMinus) := by
              simp only [v₁, v₂]; abel
        _ = q + μ • ezPlus := by rw [neg_smul, neg_add_cancel, add_zero, hey, add_zero]
    have hpm : siteInd (q + ezPlus) d + siteInd (q + ezMinus) d =
        siteInd (q + (-μ) • ezPlus) d + siteInd (q + μ • ezPlus) d := by
      rcases hμ with rfl | rfl
      · have hneg : (-1 : ℤ) • (ezPlus : ChamonSite αx αy αz) = ezMinus := by
          rw [zsmul_chamonSite]; ext <;> simp [ezPlus_def, ezMinus_def]
        rw [hneg, one_zsmul, add_comm]
      · have hneg : (-1 : ℤ) • (ezPlus : ChamonSite αx αy αz) = ezMinus := by
          rw [zsmul_chamonSite]; ext <;> simp [ezPlus_def, ezMinus_def]
        rw [neg_neg, one_zsmul, hneg]
    have hpoint : ∀ l l' : Fin α,
        siteInd (q + eyPlus + l.val • v₁ + l'.val • v₂) d +
          siteInd (q + eyMinus + l.val • v₁ + l'.val • v₂) d +
          siteInd (q + ezPlus + l.val • v₁ + l'.val • v₂) d +
          siteInd (q + ezMinus + l.val • v₁ + l'.val • v₂) d =
        siteInd (q + (-μ) • ezPlus + l.val • v₁ + l'.val • v₂) d +
          siteInd (q + (-μ) • ezPlus + l.val • v₁ + l'.val • v₂ + v₁) d +
          siteInd (q + (-μ) • ezPlus + l.val • v₁ + l'.val • v₂ + v₂) d +
          siteInd (q + (-μ) • ezPlus + l.val • v₁ + l'.val • v₂ + v₁ + v₂) d := by
      intro l l'
      have ha : q + (-μ) • ezPlus + l.val • v₁ + l'.val • v₂ + v₁ =
          q + eyPlus + l.val • v₁ + l'.val • v₂ := by rw [← hq1]; abel
      have hb : q + (-μ) • ezPlus + l.val • v₁ + l'.val • v₂ + v₂ =
          q + eyMinus + l.val • v₁ + l'.val • v₂ := by rw [← hq2]; abel
      have hc : q + (-μ) • ezPlus + l.val • v₁ + l'.val • v₂ + v₁ + v₂ =
          q + μ • ezPlus + l.val • v₁ + l'.val • v₂ := by rw [← hq3]; abel
      rw [hc, ha, hb]
      rcases hμ with rfl | rfl
      · have hneg : (-1 : ℤ) • (ezPlus : ChamonSite αx αy αz) = ezMinus := by
          rw [zsmul_chamonSite]; ext <;> simp [ezPlus_def, ezMinus_def]
        rw [hneg, one_zsmul]; ring
      · have hneg : (-1 : ℤ) • (ezPlus : ChamonSite αx αy αz) = ezMinus := by
          rw [zsmul_chamonSite]; ext <;> simp [ezPlus_def, ezMinus_def]
        rw [neg_neg, one_zsmul, hneg]; ring
    refine (Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => hpoint l l').trans ?_
    exact sum_fin_2d_telescope_zmod2 α (q + (-μ) • ezPlus) v₁ v₂ (fun p => siteInd p d)
  simp only [tiledSqXVec_apply]
  simp_rw [← Finset.sum_add_distrib]
  have hshift : ∀ ky : Fin βy, ∀ kz : Fin βz,
      sqXSingleVec (g + eyPlus + (2 * ky.val * α) • eyPlus + (2 * kz.val * α) • ezPlus) μ α d +
      sqXSingleVec (g + eyMinus + (2 * ky.val * α) • eyPlus + (2 * kz.val * α) • ezPlus) μ α d +
      sqXSingleVec (g + ezPlus + (2 * ky.val * α) • eyPlus + (2 * kz.val * α) • ezPlus) μ α d +
      sqXSingleVec (g + ezMinus + (2 * ky.val * α) • eyPlus + (2 * kz.val * α) • ezPlus) μ α d =
      siteInd (p₀ + (2 * ky.val * α) • eyPlus + (2 * kz.val * α) • ezPlus) d +
      siteInd (p₀ + (2 * ky.val * α) • eyPlus + (2 * kz.val * α) • ezPlus + α • v₁) d +
      siteInd (p₀ + (2 * ky.val * α) • eyPlus + (2 * kz.val * α) • ezPlus + α • v₂) d +
      siteInd (p₀ + (2 * ky.val * α) • eyPlus + (2 * kz.val * α) • ezPlus + α • v₁ + α • v₂) d := by
    intro ky kz
    set q := g + (2 * ky.val * α) • eyPlus + (2 * kz.val * α) • ezPlus
    have e1 : g + eyPlus + (2 * ky.val * α) • eyPlus + (2 * kz.val * α) • ezPlus = q + eyPlus := by
      simp only [q]; abel
    have e2 : g + eyMinus + (2 * ky.val * α) • eyPlus + (2 * kz.val * α) • ezPlus =
        q + eyMinus := by
      simp only [q]; abel
    have e3 : g + ezPlus + (2 * ky.val * α) • eyPlus + (2 * kz.val * α) • ezPlus = q + ezPlus := by
      simp only [q]; abel
    have e4 : g + ezMinus + (2 * ky.val * α) • eyPlus + (2 * kz.val * α) • ezPlus =
        q + ezMinus := by
      simp only [q]; abel
    have ep : q + (-μ) • ezPlus = p₀ + (2 * ky.val * α) • eyPlus + (2 * kz.val * α) • ezPlus := by
      simp only [q, p₀]; abel
    rw [e1, e2, e3, e4, hstep q, ep]
  simp_rw [hshift, Finset.sum_add_distrib]
  have h12 :
      (∑ ky : Fin βy, ∑ kz : Fin βz,
        siteInd (p₀ + (2 * ky.val * α) • eyPlus + (2 * kz.val * α) • ezPlus + α • v₁) d) =
      ∑ ky : Fin βy, ∑ kz : Fin βz,
        siteInd (p₀ + (2 * ky.val * α) • eyPlus + (2 * kz.val * α) • ezPlus + α • v₂) d := by
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun kz _ => ?_
    have hdiff : ∀ ky : Fin βy,
        p₀ + (2 * ky.val * α) • eyPlus + (2 * kz.val * α) • ezPlus + α • v₁ =
        ((p₀ + (2 * kz.val * α) • ezPlus + α • v₂).1,
         (p₀ + (2 * kz.val * α) • ezPlus + α • v₂).2.1 +
           ((2 * ky.val * α : ℕ) : ZMod (2 * αy)) + ((2 * (1 : ℤ) * α : ℤ) : ZMod (2 * αy)),
         (p₀ + (2 * kz.val * α) • ezPlus + α • v₂).2.2) := by
      intro ky
      ext <;>
        simp only [v₁, v₂, nsmul_chamonSite, zsmul_chamonSite, eyPlus_def, eyMinus_def, ezPlus_def,
          Prod.fst_add, Prod.snd_add] <;>
        push_cast <;> ring
    have hbase : ∀ ky : Fin βy,
        p₀ + (2 * ky.val * α) • eyPlus + (2 * kz.val * α) • ezPlus + α • v₂ =
        ((p₀ + (2 * kz.val * α) • ezPlus + α • v₂).1,
         (p₀ + (2 * kz.val * α) • ezPlus + α • v₂).2.1 +
           ((2 * ky.val * α : ℕ) : ZMod (2 * αy)),
         (p₀ + (2 * kz.val * α) • ezPlus + α • v₂).2.2) := by
      intro ky
      ext <;>
        simp only [v₂, nsmul_chamonSite, zsmul_chamonSite, eyPlus_def, eyMinus_def, ezPlus_def,
          Prod.fst_add, Prod.snd_add] <;>
        push_cast <;> ring
    simp_rw [hdiff, hbase]
    exact sum_fin_shift_zmod_mul hαy 1 (Or.inl rfl)
      (fun y => siteInd ((p₀ + (2 * kz.val * α) • ezPlus + α • v₂).1, y,
        (p₀ + (2 * kz.val * α) • ezPlus + α • v₂).2.2) d) _
  have h03 :
      (∑ ky : Fin βy, ∑ kz : Fin βz,
        siteInd (p₀ + (2 * ky.val * α) • eyPlus + (2 * kz.val * α) • ezPlus + α • v₁ + α • v₂) d) =
      ∑ ky : Fin βy, ∑ kz : Fin βz,
        siteInd (p₀ + (2 * ky.val * α) • eyPlus + (2 * kz.val * α) • ezPlus) d := by
    refine Finset.sum_congr rfl fun ky _ => ?_
    have hdiff : ∀ kz : Fin βz,
        p₀ + (2 * ky.val * α) • eyPlus + (2 * kz.val * α) • ezPlus + α • v₁ + α • v₂ =
        ((p₀ + (2 * ky.val * α) • eyPlus).1,
         (p₀ + (2 * ky.val * α) • eyPlus).2.1,
         (p₀ + (2 * ky.val * α) • eyPlus).2.2 +
           ((2 * kz.val * α : ℕ) : ZMod (2 * αz)) + ((2 * μ * α : ℤ) : ZMod (2 * αz))) := by
      intro kz
      ext <;>
        simp only [v₁, v₂, nsmul_chamonSite, zsmul_chamonSite, eyPlus_def, eyMinus_def, ezPlus_def,
          Prod.fst_add, Prod.snd_add] <;>
        push_cast <;> ring
    have hbase : ∀ kz : Fin βz,
        p₀ + (2 * ky.val * α) • eyPlus + (2 * kz.val * α) • ezPlus =
        ((p₀ + (2 * ky.val * α) • eyPlus).1,
         (p₀ + (2 * ky.val * α) • eyPlus).2.1,
         (p₀ + (2 * ky.val * α) • eyPlus).2.2 +
           ((2 * kz.val * α : ℕ) : ZMod (2 * αz))) := by
      intro kz
      ext <;>
        simp only [nsmul_chamonSite, eyPlus_def, ezPlus_def, Prod.fst_add, Prod.snd_add] <;>
        push_cast <;> ring
    simp_rw [hdiff, hbase]
    exact sum_fin_shift_zmod_mul hαz μ hμ
      (fun z => siteInd ((p₀ + (2 * ky.val * α) • eyPlus).1,
        (p₀ + (2 * ky.val * α) • eyPlus).2.1, z) d) _
  rw [h12, h03]
  set A := ∑ ky : Fin βy, ∑ kz : Fin βz,
    siteInd (p₀ + (2 * ky.val * α) • eyPlus + (2 * kz.val * α) • ezPlus) d
  set B := ∑ ky : Fin βy, ∑ kz : Fin βz,
    siteInd (p₀ + (2 * ky.val * α) • eyPlus + (2 * kz.val * α) • ezPlus + α • v₂) d
  calc A + B + B + A = (A + A) + (B + B) := by ring
    _ = 0 := by rw [zmod2_add_self, zmod2_add_self, add_zero]

private lemma tiledSqZVec_four_sum_eq_zero {αx αy αz α βy βx : ℕ}
    [NeZero βy] [NeZero βx] (hαy : βy * α = αy) (hαx : βx * α = αx)
    (g : ChamonSite αx αy αz) (ν : ℤ) (hν : ν = 1 ∨ ν = -1)
    (d : ChamonData αx αy αz) :
    tiledSqZVec (g + exPlus) ν α βy βx d + tiledSqZVec (g + exMinus) ν α βy βx d +
      tiledSqZVec (g + eyPlus) ν α βy βx d + tiledSqZVec (g + eyMinus) ν α βy βx d = 0 := by
  let w₁ : ChamonSite αx αy αz := ν • exPlus + eyPlus
  let w₂ : ChamonSite αx αy αz := ν • exPlus + eyMinus
  let p₀ : ChamonSite αx αy αz := g + (-ν) • exPlus
  have hstep : ∀ (q : ChamonSite αx αy αz),
      sqZSingleVec (q + exPlus) ν α d + sqZSingleVec (q + exMinus) ν α d +
        sqZSingleVec (q + eyPlus) ν α d + sqZSingleVec (q + eyMinus) ν α d =
      siteInd (q + (-ν) • exPlus) d + siteInd (q + (-ν) • exPlus + α • w₁) d +
        siteInd (q + (-ν) • exPlus + α • w₂) d +
        siteInd (q + (-ν) • exPlus + α • w₁ + α • w₂) d := by
    intro q
    simp only [sqZSingleVec_apply]
    simp_rw [← Finset.sum_add_distrib]
    have hq1 : q + (-ν) • exPlus + w₁ = q + eyPlus := by
      simp only [w₁]; rw [neg_smul]; abel
    have hq2 : q + (-ν) • exPlus + w₂ = q + eyMinus := by
      simp only [w₂]; rw [neg_smul]; abel
    have hq3 : q + (-ν) • exPlus + w₁ + w₂ = q + ν • exPlus := by
      have hey : (eyPlus : ChamonSite αx αy αz) + eyMinus = 0 := by
        ext <;> simp [eyPlus_def, eyMinus_def]
      calc q + (-ν) • exPlus + w₁ + w₂
          = q + ((-ν) • exPlus + ν • exPlus) + ν • exPlus + (eyPlus + eyMinus) := by
              simp only [w₁, w₂]; abel
        _ = q + ν • exPlus := by rw [neg_smul, neg_add_cancel, add_zero, hey, add_zero]
    have hpoint : ∀ l l' : Fin α,
        siteInd (q + exPlus + l.val • w₁ + l'.val • w₂) d +
          siteInd (q + exMinus + l.val • w₁ + l'.val • w₂) d +
          siteInd (q + eyPlus + l.val • w₁ + l'.val • w₂) d +
          siteInd (q + eyMinus + l.val • w₁ + l'.val • w₂) d =
        siteInd (q + (-ν) • exPlus + l.val • w₁ + l'.val • w₂) d +
          siteInd (q + (-ν) • exPlus + l.val • w₁ + l'.val • w₂ + w₁) d +
          siteInd (q + (-ν) • exPlus + l.val • w₁ + l'.val • w₂ + w₂) d +
          siteInd (q + (-ν) • exPlus + l.val • w₁ + l'.val • w₂ + w₁ + w₂) d := by
      intro l l'
      have ha : q + (-ν) • exPlus + l.val • w₁ + l'.val • w₂ + w₁ =
          q + eyPlus + l.val • w₁ + l'.val • w₂ := by rw [← hq1]; abel
      have hb : q + (-ν) • exPlus + l.val • w₁ + l'.val • w₂ + w₂ =
          q + eyMinus + l.val • w₁ + l'.val • w₂ := by rw [← hq2]; abel
      have hc : q + (-ν) • exPlus + l.val • w₁ + l'.val • w₂ + w₁ + w₂ =
          q + ν • exPlus + l.val • w₁ + l'.val • w₂ := by rw [← hq3]; abel
      rw [hc, ha, hb]
      rcases hν with rfl | rfl
      · have hneg : (-1 : ℤ) • (exPlus : ChamonSite αx αy αz) = exMinus := by
          rw [zsmul_chamonSite]; ext <;> simp [exPlus_def, exMinus_def]
        rw [hneg, one_zsmul]; ring
      · have hneg : (-1 : ℤ) • (exPlus : ChamonSite αx αy αz) = exMinus := by
          rw [zsmul_chamonSite]; ext <;> simp [exPlus_def, exMinus_def]
        rw [neg_neg, one_zsmul, hneg]; ring
    refine (Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => hpoint l l').trans ?_
    exact sum_fin_2d_telescope_zmod2 α (q + (-ν) • exPlus) w₁ w₂ (fun p => siteInd p d)
  simp only [tiledSqZVec_apply]
  simp_rw [← Finset.sum_add_distrib]
  have hshift : ∀ ky : Fin βy, ∀ kx : Fin βx,
      sqZSingleVec (g + exPlus + (2 * ky.val * α) • eyPlus + (2 * kx.val * α) • exPlus) ν α d +
      sqZSingleVec (g + exMinus + (2 * ky.val * α) • eyPlus + (2 * kx.val * α) • exPlus) ν α d +
      sqZSingleVec (g + eyPlus + (2 * ky.val * α) • eyPlus + (2 * kx.val * α) • exPlus) ν α d +
      sqZSingleVec (g + eyMinus + (2 * ky.val * α) • eyPlus + (2 * kx.val * α) • exPlus) ν α d =
      siteInd (p₀ + (2 * ky.val * α) • eyPlus + (2 * kx.val * α) • exPlus) d +
      siteInd (p₀ + (2 * ky.val * α) • eyPlus + (2 * kx.val * α) • exPlus + α • w₁) d +
      siteInd (p₀ + (2 * ky.val * α) • eyPlus + (2 * kx.val * α) • exPlus + α • w₂) d +
      siteInd (p₀ + (2 * ky.val * α) • eyPlus + (2 * kx.val * α) • exPlus + α • w₁ + α • w₂) d := by
    intro ky kx
    set q := g + (2 * ky.val * α) • eyPlus + (2 * kx.val * α) • exPlus
    have e1 : g + exPlus + (2 * ky.val * α) • eyPlus + (2 * kx.val * α) • exPlus = q + exPlus := by
      simp only [q]; abel
    have e2 : g + exMinus + (2 * ky.val * α) • eyPlus + (2 * kx.val * α) • exPlus =
        q + exMinus := by
      simp only [q]; abel
    have e3 : g + eyPlus + (2 * ky.val * α) • eyPlus + (2 * kx.val * α) • exPlus = q + eyPlus := by
      simp only [q]; abel
    have e4 : g + eyMinus + (2 * ky.val * α) • eyPlus + (2 * kx.val * α) • exPlus =
        q + eyMinus := by
      simp only [q]; abel
    have ep : q + (-ν) • exPlus = p₀ + (2 * ky.val * α) • eyPlus + (2 * kx.val * α) • exPlus := by
      simp only [q, p₀]; abel
    rw [e1, e2, e3, e4, hstep q, ep]
  simp_rw [hshift, Finset.sum_add_distrib]
  have h12 :
      (∑ ky : Fin βy, ∑ kx : Fin βx,
        siteInd (p₀ + (2 * ky.val * α) • eyPlus + (2 * kx.val * α) • exPlus + α • w₁) d) =
      ∑ ky : Fin βy, ∑ kx : Fin βx,
        siteInd (p₀ + (2 * ky.val * α) • eyPlus + (2 * kx.val * α) • exPlus + α • w₂) d := by
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun kx _ => ?_
    have hdiff : ∀ ky : Fin βy,
        p₀ + (2 * ky.val * α) • eyPlus + (2 * kx.val * α) • exPlus + α • w₁ =
        ((p₀ + (2 * kx.val * α) • exPlus + α • w₂).1,
         (p₀ + (2 * kx.val * α) • exPlus + α • w₂).2.1 +
           ((2 * ky.val * α : ℕ) : ZMod (2 * αy)) + ((2 * (1 : ℤ) * α : ℤ) : ZMod (2 * αy)),
         (p₀ + (2 * kx.val * α) • exPlus + α • w₂).2.2) := by
      intro ky
      ext <;>
        simp only [w₁, w₂, nsmul_chamonSite, zsmul_chamonSite, eyPlus_def, eyMinus_def, exPlus_def,
          Prod.fst_add, Prod.snd_add] <;>
        push_cast <;> ring
    have hbase : ∀ ky : Fin βy,
        p₀ + (2 * ky.val * α) • eyPlus + (2 * kx.val * α) • exPlus + α • w₂ =
        ((p₀ + (2 * kx.val * α) • exPlus + α • w₂).1,
         (p₀ + (2 * kx.val * α) • exPlus + α • w₂).2.1 +
           ((2 * ky.val * α : ℕ) : ZMod (2 * αy)),
         (p₀ + (2 * kx.val * α) • exPlus + α • w₂).2.2) := by
      intro ky
      ext <;>
        simp only [w₂, nsmul_chamonSite, zsmul_chamonSite, eyPlus_def, eyMinus_def, exPlus_def,
          Prod.fst_add, Prod.snd_add] <;>
        push_cast <;> ring
    simp_rw [hdiff, hbase]
    exact sum_fin_shift_zmod_mul hαy 1 (Or.inl rfl)
      (fun y => siteInd ((p₀ + (2 * kx.val * α) • exPlus + α • w₂).1, y,
        (p₀ + (2 * kx.val * α) • exPlus + α • w₂).2.2) d) _
  have h03 :
      (∑ ky : Fin βy, ∑ kx : Fin βx,
        siteInd (p₀ + (2 * ky.val * α) • eyPlus + (2 * kx.val * α) • exPlus + α • w₁ + α • w₂) d) =
      ∑ ky : Fin βy, ∑ kx : Fin βx,
        siteInd (p₀ + (2 * ky.val * α) • eyPlus + (2 * kx.val * α) • exPlus) d := by
    refine Finset.sum_congr rfl fun ky _ => ?_
    have hdiff : ∀ kx : Fin βx,
        p₀ + (2 * ky.val * α) • eyPlus + (2 * kx.val * α) • exPlus + α • w₁ + α • w₂ =
        ((p₀ + (2 * ky.val * α) • eyPlus).1 +
           ((2 * kx.val * α : ℕ) : ZMod (2 * αx)) + ((2 * ν * α : ℤ) : ZMod (2 * αx)),
         (p₀ + (2 * ky.val * α) • eyPlus).2.1,
         (p₀ + (2 * ky.val * α) • eyPlus).2.2) := by
      intro kx
      ext <;>
        simp only [w₁, w₂, nsmul_chamonSite, zsmul_chamonSite, eyPlus_def, eyMinus_def, exPlus_def,
          Prod.fst_add, Prod.snd_add] <;>
        push_cast <;> ring
    have hbase : ∀ kx : Fin βx,
        p₀ + (2 * ky.val * α) • eyPlus + (2 * kx.val * α) • exPlus =
        ((p₀ + (2 * ky.val * α) • eyPlus).1 + ((2 * kx.val * α : ℕ) : ZMod (2 * αx)),
         (p₀ + (2 * ky.val * α) • eyPlus).2.1,
         (p₀ + (2 * ky.val * α) • eyPlus).2.2) := by
      intro kx
      ext <;>
        simp only [nsmul_chamonSite, eyPlus_def, exPlus_def, Prod.fst_add, Prod.snd_add] <;>
        push_cast <;> ring
    simp_rw [hdiff, hbase]
    exact sum_fin_shift_zmod_mul hαx ν hν
      (fun x => siteInd (x, (p₀ + (2 * ky.val * α) • eyPlus).2.1,
        (p₀ + (2 * ky.val * α) • eyPlus).2.2) d) _
  rw [h12, h03]
  set A := ∑ ky : Fin βy, ∑ kx : Fin βx,
    siteInd (p₀ + (2 * ky.val * α) • eyPlus + (2 * kx.val * α) • exPlus) d
  set B := ∑ ky : Fin βy, ∑ kx : Fin βx,
    siteInd (p₀ + (2 * ky.val * α) • eyPlus + (2 * kx.val * α) • exPlus + α • w₂) d
  calc A + B + B + A = (A + A) + (B + B) := by ring
    _ = 0 := by rw [zmod2_add_self, zmod2_add_self, add_zero]

/-- Every tiled square $X$ operator commutes with all Chamon stabilizers. -/
theorem symplecticPairing_stab_tiledSqX {αx αy αz α βy βz : ℕ}
    [NeZero αx] [NeZero αy] [NeZero αz] [NeZero βy] [NeZero βz]
    (hαy : βy * α = αy) (hαz : βz * α = αz)
    (g : ChamonSite αx αy αz) (μ : ℤ) (hμ : μ = 1 ∨ μ = -1)
    (s : ChamonStabSite αx αy αz) :
    symplecticPairing (stabXVec s) (stabZVec s) (tiledSqXVec g μ α βy βz) 0 = 0 := by
  rw [symplecticPairing_stab]
  simp only [Pi.zero_apply, add_zero, zero_add]
  have h0 : siteParity (s.1 + exPlus) = 0 := parity_add_step s exPlus siteParity_exPlus
  set d₀ : ChamonData αx αy αz := ⟨s.1 + exPlus, h0⟩
  have hshift : ∀ (e : ChamonSite αx αy αz) (he : siteParity e = 1),
      tiledSqXVec g μ α βy βz ⟨s.1 + e, parity_add_step s e he⟩ =
        tiledSqXVec (g + (exPlus - e)) μ α βy βz d₀ := by
    intro e he
    simp only [tiledSqXVec_apply, sqXSingleVec_apply]
    refine Finset.sum_congr rfl fun ky _ => Finset.sum_congr rfl fun kz _ =>
      Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
    simp only [siteInd_apply, d₀]
    refine ite_zmod2_congr ⟨fun h => ?_, fun h => ?_⟩
    · calc s.1 + exPlus = (s.1 + e) + (exPlus - e) := by abel
        _ = _ := by rw [h]; abel
    · calc s.1 + e = (s.1 + exPlus) - (exPlus - e) := by abel
        _ = _ := by rw [h]; abel
  rw [hshift eyPlus siteParity_eyPlus, hshift eyMinus siteParity_eyMinus,
    hshift ezPlus siteParity_ezPlus, hshift ezMinus siteParity_ezMinus]
  have e1 : g + (exPlus - eyPlus) = (g + exPlus) + eyMinus := by
    ext <;> simp only [eyPlus_def, eyMinus_def, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
      Prod.snd_sub] <;> ring
  have e2 : g + (exPlus - eyMinus) = (g + exPlus) + eyPlus := by
    ext <;> simp only [eyPlus_def, eyMinus_def, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
      Prod.snd_sub] <;> ring
  have e3 : g + (exPlus - ezPlus) = (g + exPlus) + ezMinus := by
    ext <;> simp only [ezPlus_def, ezMinus_def, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
      Prod.snd_sub] <;> ring
  have e4 : g + (exPlus - ezMinus) = (g + exPlus) + ezPlus := by
    ext <;> simp only [ezPlus_def, ezMinus_def, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
      Prod.snd_sub] <;> ring
  rw [e1, e2, e3, e4]
  have h := tiledSqXVec_four_sum_eq_zero hαy hαz (g + exPlus) μ hμ d₀
  linear_combination h

/-- Every tiled square $Z$ operator commutes with all Chamon stabilizers. -/
theorem symplecticPairing_stab_tiledSqZ {αx αy αz α βy βx : ℕ}
    [NeZero αx] [NeZero αy] [NeZero αz] [NeZero βy] [NeZero βx]
    (hαy : βy * α = αy) (hαx : βx * α = αx)
    (g : ChamonSite αx αy αz) (ν : ℤ) (hν : ν = 1 ∨ ν = -1)
    (s : ChamonStabSite αx αy αz) :
    symplecticPairing (stabXVec s) (stabZVec s) 0 (tiledSqZVec g ν α βy βx) = 0 := by
  rw [symplecticPairing_stab]
  simp only [Pi.zero_apply, add_zero, zero_add]
  have h0 : siteParity (s.1 + ezPlus) = 0 := parity_add_step s ezPlus siteParity_ezPlus
  set d₀ : ChamonData αx αy αz := ⟨s.1 + ezPlus, h0⟩
  have hshift : ∀ (e : ChamonSite αx αy αz) (he : siteParity e = 1),
      tiledSqZVec g ν α βy βx ⟨s.1 + e, parity_add_step s e he⟩ =
        tiledSqZVec (g + (ezPlus - e)) ν α βy βx d₀ := by
    intro e he
    simp only [tiledSqZVec_apply, sqZSingleVec_apply]
    refine Finset.sum_congr rfl fun ky _ => Finset.sum_congr rfl fun kx _ =>
      Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
    simp only [siteInd_apply, d₀]
    refine ite_zmod2_congr ⟨fun h => ?_, fun h => ?_⟩
    · calc s.1 + ezPlus = (s.1 + e) + (ezPlus - e) := by abel
        _ = _ := by rw [h]; abel
    · calc s.1 + e = (s.1 + ezPlus) - (ezPlus - e) := by abel
        _ = _ := by rw [h]; abel
  rw [hshift exPlus siteParity_exPlus, hshift exMinus siteParity_exMinus,
    hshift eyPlus siteParity_eyPlus, hshift eyMinus siteParity_eyMinus]
  have e1 : g + (ezPlus - exPlus) = (g + ezPlus) + exMinus := by
    ext <;> simp only [exPlus_def, exMinus_def, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
      Prod.snd_sub] <;> ring
  have e2 : g + (ezPlus - exMinus) = (g + ezPlus) + exPlus := by
    ext <;> simp only [exPlus_def, exMinus_def, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
      Prod.snd_sub] <;> ring
  have e3 : g + (ezPlus - eyPlus) = (g + ezPlus) + eyMinus := by
    ext <;> simp only [eyPlus_def, eyMinus_def, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
      Prod.snd_sub] <;> ring
  have e4 : g + (ezPlus - eyMinus) = (g + ezPlus) + eyPlus := by
    ext <;> simp only [eyPlus_def, eyMinus_def, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
      Prod.snd_sub] <;> ring
  rw [e1, e2, e3, e4]
  have h := tiledSqZVec_four_sum_eq_zero hαy hαx (g + ezPlus) ν hν d₀
  linear_combination h

/-! ### Overlap parity, Lemma 1, Theorem 2, example, and Case-1 counterexamples -/

private lemma zmod_mul_add_eq_zero_iff {α β m : ℕ} [NeZero α] [NeZero m]
    (h : β * α = m) (k : Fin β) (a : ℕ) (ha : a < 2 * α) (c : ℤ) (hc : c = 1 ∨ c = -1) :
    ((2 * k.val * α : ℕ) : ZMod (2 * m)) + ((c * a : ℤ) : ZMod (2 * m)) = 0 ↔
      k.val = 0 ∧ a = 0 := by
  have : NeZero (2 * m) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne m)⟩
  have h2m : 2 * m = 2 * β * α := by rw [← h]; ring
  have hαpos : 0 < α := Nat.pos_of_ne_zero (NeZero.ne α)
  have hk_lt : 2 * k.val * α + a < 2 * m := by
    rw [h2m]
    have h2 : 2 * (k.val + 1) * α ≤ 2 * β * α :=
      Nat.mul_le_mul_right α (Nat.mul_le_mul_left 2 k.isLt)
    have h3 : 2 * (k.val + 1) * α = 2 * k.val * α + 2 * α := by ring
    omega
  constructor
  · intro heq
    rcases hc with rfl | rfl
    · have hnat : ((2 * k.val * α + a : ℕ) : ZMod (2 * m)) = 0 := by
        simpa [Nat.cast_add] using heq
      have hv := congrArg ZMod.val hnat
      rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt hk_lt] at hv
      have hk0 : k.val = 0 := by
        by_contra hne
        have hk1 : 1 ≤ k.val := Nat.pos_of_ne_zero hne
        nlinarith
      exact ⟨hk0, by omega⟩
    · have hnat : ((2 * k.val * α : ℕ) : ZMod (2 * m)) = (a : ZMod (2 * m)) := by
        have : ((2 * k.val * α : ℕ) : ZMod (2 * m)) - (a : ZMod (2 * m)) = 0 := by
          simpa [sub_eq_add_neg] using heq
        exact sub_eq_zero.mp this
      have hv := congrArg ZMod.val hnat
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at hv
      have hk0 : k.val = 0 := by
        by_contra hne
        have hk1 : 1 ≤ k.val := Nat.pos_of_ne_zero hne
        nlinarith
      exact ⟨hk0, by rw [hk0] at hv; simp at hv; exact hv.symm⟩
  · rintro ⟨hk, ha0⟩; simp [hk, ha0]

private lemma zmod_mul_add_ne_neg_c {α β m : ℕ} [NeZero α] [NeZero m]
    (h : β * α = m) (k : Fin β) (a : ℕ) (ha : a + 1 < 2 * α) (c : ℤ) (hc : c = 1 ∨ c = -1) :
    ((2 * k.val * α : ℕ) : ZMod (2 * m)) + ((c * a : ℤ) : ZMod (2 * m)) ≠
      ((-c : ℤ) : ZMod (2 * m)) := by
  intro heq
  have h0 : ((2 * k.val * α : ℕ) : ZMod (2 * m)) + ((c * (a + 1 : ℕ) : ℤ) : ZMod (2 * m)) = 0 := by
    push_cast at heq ⊢; linear_combination heq
  have := (zmod_mul_add_eq_zero_iff h k (a + 1) ha c hc).mp h0
  omega

private lemma zmod_two_mul_fin_prod_eq_iff {α βy αy : ℕ} [NeZero αy]
    (h : βy * α = αy) (j j' : Fin α) (ky ky' : Fin βy) :
    ((2 * j.val : ℕ) : ZMod (2 * αy)) + ((2 * ky.val * α : ℕ) : ZMod (2 * αy)) =
      ((2 * j'.val : ℕ) : ZMod (2 * αy)) + ((2 * ky'.val * α : ℕ) : ZMod (2 * αy)) ↔
      j = j' ∧ ky = ky' := by
  have : NeZero (2 * αy) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne αy)⟩
  constructor
  · intro heq
    have hnat : ((2 * j.val + 2 * ky.val * α : ℕ) : ZMod (2 * αy)) =
        ((2 * j'.val + 2 * ky'.val * α : ℕ) : ZMod (2 * αy)) := by
      simpa [Nat.cast_add] using heq
    have hlt1 : 2 * j.val + 2 * ky.val * α < 2 * αy := by
      have : (ky.val + 1) * α ≤ βy * α := Nat.mul_le_mul_right α ky.isLt
      nlinarith [j.isLt]
    have hlt2 : 2 * j'.val + 2 * ky'.val * α < 2 * αy := by
      have : (ky'.val + 1) * α ≤ βy * α := Nat.mul_le_mul_right α ky'.isLt
      nlinarith [j'.isLt]
    have hv := congrArg ZMod.val hnat
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
    have hsum : j.val + ky.val * α = j'.val + ky'.val * α :=
      Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by linarith)
    have hky : ky.val = ky'.val := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (ky.val + 1) * α ≤ ky'.val * α := Nat.mul_le_mul_right α hlt
        nlinarith [j.isLt]
      · have : (ky'.val + 1) * α ≤ ky.val * α := Nat.mul_le_mul_right α hgt
        nlinarith [j'.isLt]
    exact ⟨Fin.ext (by nlinarith), Fin.ext hky⟩
  · rintro ⟨rfl, rfl⟩; rfl

private lemma siteParity_tiledSqX_pt {αx αy αz α : ℕ}
    (i : Fin 4) (j lx lx' : Fin α) (ky kz : ℕ) (μ : ℤ) (hμ : μ = 1 ∨ μ = -1) :
    siteParity (baseGen αx αy αz i + (2 * j.val) • eyPlus +
      (2 * ky * α) • eyPlus + (2 * kz * α) • ezPlus +
      lx.val • (μ • ezPlus + eyPlus) + lx'.val • (μ • ezPlus + eyMinus)) = 0 := by
  rw [siteParity_eq_coordParity]
  have hg := siteParity_baseGen αx αy αz i
  rw [siteParity_eq_coordParity] at hg
  have h1 : ∀ k : ℕ, coordParity ((k : ZMod (2 * αy))) =
      coordParity ((k : ZMod (2 * αz)) * (μ : ZMod (2 * αz))) := by
    intro k
    rcases hμ with rfl | rfl
    · simp only [Int.cast_one, mul_one, coordParity_def, map_natCast]
    · simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one]
      rw [coordParity_neg]
      simp only [coordParity_def, map_natCast]
  have h2 : ∀ k : ℕ, coordParity ((k : ZMod (2 * αy)) * (-1)) =
      coordParity ((k : ZMod (2 * αz)) * (μ : ZMod (2 * αz))) := by
    intro k
    rw [mul_neg, mul_one, coordParity_neg]
    exact h1 k
  simp only [nsmul_chamonSite, zsmul_chamonSite, eyPlus_def, eyMinus_def, ezPlus_def,
    Prod.fst_add, Prod.snd_add, mul_zero, add_zero, zero_add, mul_one, coordParity_add,
    Nat.cast_mul, Nat.cast_ofNat, coordParity_two_mul_nat]
  rw [show (2 : ZMod (2 * αy)) * ky * α = 2 * ((ky * α : ℕ) : ZMod (2 * αy)) by push_cast; ring,
    show (2 : ZMod (2 * αz)) * kz * α = 2 * ((kz * α : ℕ) : ZMod (2 * αz)) by push_cast; ring,
    coordParity_two_mul_nat, coordParity_two_mul_nat, h1 lx.val, h2 lx'.val]
  linear_combination hg +
    zmod2_add_self (coordParity ((lx.val : ZMod (2 * αz)) * (μ : ZMod (2 * αz)))) +
    zmod2_add_self (coordParity ((lx'.val : ZMod (2 * αz)) * (μ : ZMod (2 * αz))))

/-- Exact overlap parity of tiled square $X$ and $Z$ operators with repaired orientations:
`tiledSqXVec ⬝ᵥ tiledSqZVec = if (i, j) = (i', j') then (βy : ZMod 2) else 0`. -/
theorem tiledSqXVec_dotProduct_tiledSqZVec {αx αy αz α βx βy βz : ℕ}
    [NeZero αx] [NeZero αy] [NeZero αz] [NeZero α] [NeZero βx] [NeZero βz]
    (hαx : βx * α = αx) (hαy : βy * α = αy) (hαz : βz * α = αz)
    (i i' : Fin 4) (j j' : Fin α) :
    tiledSqXVec (baseGen αx αy αz i + (2 * j.val) • eyPlus) (repairedMu i) α βy βz ⬝ᵥ
      tiledSqZVec (baseGen αx αy αz i' + (2 * j'.val) • eyPlus) (repairedNu i') α βy βx =
      if i = i' ∧ j = j' then (βy : ZMod 2) else 0 := by
  let Px (a : Fin βy × Fin βz × Fin α × Fin α) : ChamonSite αx αy αz :=
    baseGen αx αy αz i + (2 * j.val) • eyPlus +
      (2 * a.1.val * α) • eyPlus + (2 * a.2.1.val * α) • ezPlus +
      a.2.2.1.val • (repairedMu i • ezPlus + eyPlus) +
      a.2.2.2.val • (repairedMu i • ezPlus + eyMinus)
  let Pz (b : Fin βy × Fin βx × Fin α × Fin α) : ChamonSite αx αy αz :=
    baseGen αx αy αz i' + (2 * j'.val) • eyPlus +
      (2 * b.1.val * α) • eyPlus + (2 * b.2.1.val * α) • exPlus +
      b.2.2.1.val • (repairedNu i' • exPlus + eyPlus) +
      b.2.2.2.val • (repairedNu i' • exPlus + eyMinus)
  have hexpand :
      tiledSqXVec (baseGen αx αy αz i + (2 * j.val) • eyPlus) (repairedMu i) α βy βz ⬝ᵥ
        tiledSqZVec (baseGen αx αy αz i' + (2 * j'.val) • eyPlus) (repairedNu i') α βy βx =
      ∑ a : Fin βy × Fin βz × Fin α × Fin α, ∑ b : Fin βy × Fin βx × Fin α × Fin α,
        if Px a = Pz b then (1 : ZMod 2) else 0 := by
    have hX : tiledSqXVec (baseGen αx αy αz i + (2 * j.val) • eyPlus) (repairedMu i) α βy βz =
        ∑ a : Fin βy × Fin βz × Fin α × Fin α, siteInd (Px a) := by
      funext d
      simp only [tiledSqXVec_apply, sqXSingleVec_apply, Finset.sum_apply, Px]
      simp_rw [← Fintype.sum_prod_type']
    have hZ : tiledSqZVec (baseGen αx αy αz i' + (2 * j'.val) • eyPlus) (repairedNu i') α βy βx =
        ∑ b : Fin βy × Fin βx × Fin α × Fin α, siteInd (Pz b) := by
      funext d
      simp only [tiledSqZVec_apply, sqZSingleVec_apply, Finset.sum_apply, Pz]
      simp_rw [← Fintype.sum_prod_type']
    rw [hX, hZ, sum_dotProduct]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [dotProduct_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [siteInd_dotProduct _ (siteParity_tiledSqX_pt i j a.2.2.1 a.2.2.2 a.1.val a.2.1.val
      (repairedMu i) (repairedMu_pm_one i)), siteInd_apply]
  rw [hexpand]
  have hsolve : ∀ a b, Px a = Pz b ↔
      i = i' ∧ j = j' ∧ a.1 = b.1 ∧ a.2.1.val = 0 ∧ b.2.1.val = 0 ∧
      a.2.2.1.val = 0 ∧ a.2.2.2.val = 0 ∧ b.2.2.1.val = 0 ∧ b.2.2.2.val = 0 := by
    rintro ⟨ky, kz, lx, lx'⟩ ⟨ky', kx', lz, lz'⟩
    constructor
    · intro heq
      have hx := congrArg Prod.fst heq
      have hy := congrArg (fun p => p.2.1) heq
      have hz := congrArg (fun p => p.2.2) heq
      simp only [Px, Pz, nsmul_chamonSite, zsmul_chamonSite, exPlus_def, eyPlus_def, eyMinus_def,
        ezPlus_def, Prod.fst_add, Prod.snd_add, mul_zero, mul_one, add_zero, zero_add] at hx hy hz
      have hx_rew :
          ((2 * kx'.val * α : ℕ) : ZMod (2 * αx)) +
            ((repairedNu i' * (lz.val + lz'.val : ℕ) : ℤ) : ZMod (2 * αx)) =
          (baseGen αx αy αz i).1 - (baseGen αx αy αz i').1 := by
        push_cast at hx ⊢; linear_combination -hx
      have hz_rew :
          ((2 * kz.val * α : ℕ) : ZMod (2 * αz)) +
            ((repairedMu i * (lx.val + lx'.val : ℕ) : ℤ) : ZMod (2 * αz)) =
          (baseGen αx αy αz i').2.2 - (baseGen αx αy αz i).2.2 := by
        push_cast at hz ⊢; linear_combination hz
      have hlt_z : lz.val + lz'.val + 1 < 2 * α := by omega
      have hlt_x : lx.val + lx'.val + 1 < 2 * α := by omega
      have fin4_cases : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := fun k => by
        fin_cases k <;> simp
      have hgx : (baseGen αx αy αz i).1 = (baseGen αx αy αz i').1 := by
        rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
          rcases fin4_cases i' with rfl | rfl | rfl | rfl <;>
          simp only [baseGen_zero, baseGen_one, baseGen_two, baseGen_three,
            repairedNu_zero, repairedNu_one, repairedNu_two, repairedNu_three,
            sub_self, zero_sub, sub_zero] at hx_rew ⊢
        all_goals
          first
          | exact absurd (by simpa using hx_rew)
              (zmod_mul_add_ne_neg_c hαx kx' (lz.val + lz'.val) hlt_z 1 (Or.inl rfl))
          | exact absurd (by simpa using hx_rew)
              (zmod_mul_add_ne_neg_c hαx kx' (lz.val + lz'.val) hlt_z (-1) (Or.inr rfl))
      have hgz : (baseGen αx αy αz i).2.2 = (baseGen αx αy αz i').2.2 := by
        rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
          rcases fin4_cases i' with rfl | rfl | rfl | rfl <;>
          simp only [baseGen_zero, baseGen_one, baseGen_two, baseGen_three,
            repairedMu_zero, repairedMu_one, repairedMu_two, repairedMu_three,
            sub_self, zero_sub, sub_zero] at hz_rew ⊢
        all_goals
          first
          | exact absurd (by simpa using hz_rew)
              (zmod_mul_add_ne_neg_c hαz kz (lx.val + lx'.val) hlt_x 1 (Or.inl rfl))
          | exact absurd (by simpa using hz_rew)
              (zmod_mul_add_ne_neg_c hαz kz (lx.val + lx'.val) hlt_x (-1) (Or.inr rfl))
      rw [hgx, sub_self] at hx_rew
      rw [hgz, sub_self] at hz_rew
      have hkx_lz := (zmod_mul_add_eq_zero_iff hαx kx' (lz.val + lz'.val) (by omega)
        (repairedNu i') (repairedNu_pm_one i')).mp hx_rew
      have hkz_lx := (zmod_mul_add_eq_zero_iff hαz kz (lx.val + lx'.val) (by omega)
        (repairedMu i) (repairedMu_pm_one i)).mp hz_rew
      have hii' : i = i' := by
        have hx01 : (0 : ZMod (2 * αx)) ≠ 1 := fun h => by
          have := congrArg coordParity h; simp at this
        have hz01 : (0 : ZMod (2 * αz)) ≠ 1 := fun h => by
          have := congrArg coordParity h; simp at this
        rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
          rcases fin4_cases i' with rfl | rfl | rfl | rfl <;>
          simp only [baseGen_zero, baseGen_one, baseGen_two, baseGen_three] at hgx hgz <;>
          first | rfl | exact (hx01 hgx).elim | exact (hx01 hgx.symm).elim |
            exact (hz01 hgz).elim | exact (hz01 hgz.symm).elim
      subst hii'
      have hlx0 : lx.val = 0 := by omega
      have hlx'0 : lx'.val = 0 := by omega
      have hlz0 : lz.val = 0 := by omega
      have hlz'0 : lz'.val = 0 := by omega
      simp only [hlx0, hlx'0, hlz0, hlz'0, Nat.cast_zero, zero_mul, add_zero] at hy
      have hy' : ((2 * j.val : ℕ) : ZMod (2 * αy)) + ((2 * ky.val * α : ℕ) : ZMod (2 * αy)) =
          ((2 * j'.val : ℕ) : ZMod (2 * αy)) + ((2 * ky'.val * α : ℕ) : ZMod (2 * αy)) := by
        linear_combination hy
      obtain ⟨hjj', hky⟩ := (zmod_two_mul_fin_prod_eq_iff hαy j j' ky ky').mp hy'
      exact ⟨rfl, hjj', hky, hkz_lx.1, hkx_lz.1, hlx0, hlx'0, hlz0, hlz'0⟩
    · rintro ⟨rfl, rfl, rfl, hkz, hkx, hlx, hlx', hlz, hlz'⟩
      dsimp only at hkz hkx hlx hlx' hlz hlz'
      simp only [Px, Pz, hkz, hkx, hlx, hlx', hlz, hlz', mul_zero, zero_mul, zero_nsmul, add_zero]
  by_cases hij : i = i' ∧ j = j'
  · obtain ⟨rfl, rfl⟩ := hij
    simp only [and_self, ↓reduceIte]
    have hα0 : 0 < α := Nat.pos_of_ne_zero (NeZero.ne α)
    have hβx0 : 0 < βx := Nat.pos_of_ne_zero (NeZero.ne βx)
    have hβz0 : 0 < βz := Nat.pos_of_ne_zero (NeZero.ne βz)
    rw [Fintype.sum_prod_type]
    have hinner : ∀ ky : Fin βy,
        (∑ r : Fin βz × Fin α × Fin α, ∑ b : Fin βy × Fin βx × Fin α × Fin α,
          if Px (ky, r) = Pz b then (1 : ZMod 2) else 0) = 1 := by
      intro ky
      let r0 : Fin βz × Fin α × Fin α := (⟨0, hβz0⟩, ⟨0, hα0⟩, ⟨0, hα0⟩)
      let b0 : Fin βy × Fin βx × Fin α × Fin α := (ky, ⟨0, hβx0⟩, ⟨0, hα0⟩, ⟨0, hα0⟩)
      rw [Finset.sum_eq_single r0]
      · rw [Finset.sum_eq_single b0]
        · simp [hsolve, r0, b0]
        · intro b _ hne
          rw [ite_eq_right_iff]; intro h
          obtain ⟨_, _, h1, _, h2, _, _, h3, h4⟩ := (hsolve _ _).mp h
          exact (hne (by rcases b with ⟨b1, b2, b3, b4⟩; ext <;> simp_all [b0])).elim
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro r _ hne
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [ite_eq_right_iff]; intro h
        obtain ⟨_, _, _, h1, _, h2, h3, _, _⟩ := (hsolve _ _).mp h
        exact (hne (by rcases r with ⟨r1, r2, r3⟩; ext <;> simp_all [r0])).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hinner]; simp
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    rw [ite_eq_right_iff]; intro h
    exact (hij ⟨((hsolve a b).mp h).1, ((hsolve a b).mp h).2.1⟩).elim

/-- **Lemma 1** (repaired with `repairedMu`, `repairedNu`): for equal dimensions
$\alpha_x = \alpha_y = \alpha_z = \alpha$, the $4\alpha$ square logical operators form a
logical qubit family of the Chamon model. -/
theorem lemma1_equal_dims_logicalQubits (α : ℕ) [NeZero α] :
    IsLogicalQubitFamily (eqSquareXOp (α := α)) (eqSquareZOp (α := α)) := by
  refine isLogicalQubitFamily_of_pureXZ eqSquareXVec eqSquareZVec ?_ ?_ ?_
  · intro p s
    rw [eqSquareXVec_def, ← tiledSqXVec_one_one]
    exact symplecticPairing_stab_tiledSqX (one_mul α) (one_mul α) _ _ (repairedMu_pm_one p.1) s
  · intro p s
    rw [eqSquareZVec_def, ← tiledSqZVec_one_one]
    exact symplecticPairing_stab_tiledSqZ (one_mul α) (one_mul α) _ _ (repairedNu_pm_one p.1) s
  · rintro ⟨i, j⟩ ⟨i', j'⟩
    rw [eqSquareXVec_def, eqSquareZVec_def, ← tiledSqXVec_one_one, ← tiledSqZVec_one_one]
    have h := tiledSqXVec_dotProduct_tiledSqZVec (αx := α) (αy := α) (αz := α) (α := α)
      (βx := 1) (βy := 1) (βz := 1) (one_mul α) (one_mul α) (one_mul α) i i' j j'
    simpa [Prod.mk.injEq] using h

/-- **Theorem 2** (repaired with `repairedMu`, `repairedNu`, and `Odd (αy / chamonGcd αx αy αz)`):
the $4\alpha$ tiled square logical operators form a logical qubit family of the Chamon model. -/
theorem theorem2_general_logicalQubits {αx αy αz : ℕ}
    [NeZero αx] [NeZero αy] [NeZero αz]
    (hodd : Odd (αy / chamonGcd αx αy αz)) :
    IsLogicalQubitFamily (squareXOp (αx := αx) (αy := αy) (αz := αz))
      (squareZOp (αx := αx) (αy := αy) (αz := αz)) := by
  have hα : NeZero (chamonGcd αx αy αz) := ⟨Nat.ne_of_gt (chamonGcd_pos αx αy αz)⟩
  obtain ⟨hβx, hβy, hβz⟩ := div_chamonGcd_neZero (αx := αx) (αy := αy) (αz := αz)
  have hβy_mod : ((αy / chamonGcd αx αy αz : ℕ) : ZMod 2) = 1 := by
    obtain ⟨m, hm⟩ := hodd; rw [hm]; push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]
  refine isLogicalQubitFamily_of_pureXZ squareXVec squareZVec ?_ ?_ ?_
  · intro p s
    rw [squareXVec_def]
    exact symplecticPairing_stab_tiledSqX (div_chamonGcd_mul_y _ _ _) (div_chamonGcd_mul_z _ _ _)
      _ _ (repairedMu_pm_one p.1) s
  · intro p s
    rw [squareZVec_def]
    exact symplecticPairing_stab_tiledSqZ (div_chamonGcd_mul_y _ _ _) (div_chamonGcd_mul_x _ _ _)
      _ _ (repairedNu_pm_one p.1) s
  · rintro ⟨i, j⟩ ⟨i', j'⟩
    rw [squareXVec_def, squareZVec_def]
    have h := tiledSqXVec_dotProduct_tiledSqZVec (div_chamonGcd_mul_x αx αy αz)
      (div_chamonGcd_mul_y αx αy αz) (div_chamonGcd_mul_z αx αy αz) i i' j j'
    simpa [Prod.mk.injEq, hβy_mod] using h

/-- **Case-1 counterexample to omitted `Odd βy` in Theorem 2**: at $(6, 4, 10)$,
$\alpha = 2$ and $\beta_y = 2$ is even, so $X_{L0}^0$ and $Z_{L0}^0$ commute. -/
theorem theorem2_even_betaY_counterexample :
    chamonGcd 6 4 10 = 2 ∧ Even (4 / chamonGcd 6 4 10) ∧
    symplecticPairing (squareXVec (αx := 6) (αy := 4) (αz := 10) (0, ⟨0, by decide⟩)) 0
      0 (squareZVec (αx := 6) (αy := 4) (αz := 10) (0, ⟨0, by decide⟩)) = 0 ∧
    ¬ IsLogicalQubitFamily (squareXOp (αx := 6) (αy := 4) (αz := 10))
      (squareZOp (αx := 6) (αy := 4) (αz := 10)) := by
  have hg : chamonGcd 6 4 10 = 2 := by decide
  have hα : NeZero (chamonGcd 6 4 10) := ⟨by decide⟩
  obtain ⟨hβx, hβy, hβz⟩ := div_chamonGcd_neZero (αx := 6) (αy := 4) (αz := 10)
  have hsp : symplecticPairing
      (squareXVec (αx := 6) (αy := 4) (αz := 10) (0, ⟨0, by decide⟩)) 0
      0 (squareZVec (αx := 6) (αy := 4) (αz := 10) (0, ⟨0, by decide⟩)) = 0 := by
    rw [symplecticPairing_def, zero_dotProduct, add_zero, squareXVec_def, squareZVec_def]
    rw [tiledSqXVec_dotProduct_tiledSqZVec (div_chamonGcd_mul_x 6 4 10)
      (div_chamonGcd_mul_y 6 4 10) (div_chamonGcd_mul_z 6 4 10)]
    simp only [and_self, ↓reduceIte, hg]
    decide
  refine ⟨hg, ⟨1, by rw [hg]⟩, hsp, ?_⟩
  intro hfam
  have h1 := hfam.symplecticPairing_XL_ZL (0, ⟨0, by decide⟩) (0, ⟨0, by decide⟩)
  simp only [squareXOp_def, squareZOp_def, pauliXUnitary_def, pauliZUnitary_def,
    pauliSymplecticRepr_pauliHermUnitary, ↓reduceIte] at h1
  rw [hsp] at h1
  exact absurd h1 (by decide)

/-- **Weight-9 example at `(3, 3, 3)`**: the square operator at $g_{0,1} = (0, 2, 0)$ with
$\mu = 1$ has symplectic weight $9$ and commutes with every stabilizer generator. -/
theorem example_333_sqX :
    pauliSymplecticWeight (sqXSingleVec (αx := 3) (αy := 3) (αz := 3) (0, 2, 0) 1 3) 0 = 9 ∧
    ∀ s : ChamonStabSite 3 3 3,
      symplecticPairing (stabXVec s) (stabZVec s) (sqXSingleVec (0, 2, 0) 1 3) 0 = 0 := by
  refine ⟨?_, fun s => by
    rw [← tiledSqXVec_one_one]
    exact symplecticPairing_stab_tiledSqX (one_mul 3) (one_mul 3) _ 1 (Or.inl rfl) s⟩
  let P (p : Fin 3 × Fin 3) : ChamonSite 3 3 3 :=
    (0, 2, 0) + p.1.val • ((1 : ℤ) • ezPlus + eyPlus) + p.2.val • ((1 : ℤ) • ezPlus + eyMinus)
  have hpar : ∀ p : Fin 3 × Fin 3, siteParity (P p) = 0 := fun p => by
    have h := siteParity_tiledSqX_pt (αx := 3) (αy := 3) (αz := 3) (α := 3)
      0 ⟨1, by decide⟩ p.1 p.2 0 0 1 (Or.inl rfl)
    have hpt : P p = baseGen 3 3 3 0 + (2 * 1) • eyPlus + (2 * 0 * 3) • eyPlus +
        (2 * 0 * 3) • ezPlus + p.1.val • ((1 : ℤ) • ezPlus + eyPlus) +
        p.2.val • ((1 : ℤ) • ezPlus + eyMinus) := by
      ext <;> simp [P, baseGen_zero, eyPlus_def, eyMinus_def, ezPlus_def]
    rw [hpt]; exact h
  have hinj : Function.Injective P := by
    rintro ⟨l₁, l₁'⟩ ⟨l₂, l₂'⟩ heq
    have hy := congrArg (fun p => p.2.1) heq
    have hz := congrArg (fun p => p.2.2) heq
    simp only [P, nsmul_chamonSite, zsmul_chamonSite, eyPlus_def, eyMinus_def, ezPlus_def,
      Prod.fst_add, Prod.snd_add, mul_zero, mul_one, add_zero, zero_add, Int.cast_one] at hy hz
    fin_cases l₁ <;> fin_cases l₁' <;> fin_cases l₂ <;> fin_cases l₂' <;>
      first | rfl | (exfalso; revert hy hz; decide)
  rw [pauliSymplecticWeight_def]
  symm
  calc 9 = (Finset.univ : Finset (Fin 3 × Fin 3)).card := by decide
    _ = (Finset.univ.filter fun d : ChamonData 3 3 3 =>
          sqXSingleVec (0, 2, 0) 1 3 d ≠ 0 ∨ (0 : ZMod 2) ≠ 0).card := by
        refine Finset.card_bij (fun p _ => ⟨P p, hpar p⟩) ?_ ?_ ?_
        · intro p _
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ?_⟩
          rw [sqXSingleVec_apply]
          have hsum : (∑ l : Fin 3, ∑ l' : Fin 3, siteInd (P (l, l')) ⟨P p, hpar p⟩) = 1 := by
            rw [← Fintype.sum_prod_type', Finset.sum_eq_single p]
            · simp [siteInd_apply]
            · intro q _ hne
              rw [siteInd_apply, ite_eq_right_iff.mpr (fun heq => absurd (hinj heq.symm) hne)]
            · intro h; exact (h (Finset.mem_univ _)).elim
          change (∑ l : Fin 3, ∑ l' : Fin 3, siteInd (P (l, l')) ⟨P p, hpar p⟩) ≠ 0
          rw [hsum]; decide
        · intro p _ q _ h; exact hinj (congrArg Subtype.val h)
        · intro d hd
          have hne : sqXSingleVec (0, 2, 0) 1 3 d ≠ 0 :=
            ((Finset.mem_filter.mp hd).2).resolve_right (by decide)
          rw [sqXSingleVec_apply] at hne
          by_contra hno
          push Not at hno
          apply hne
          exact Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun l' _ => by
            simp only [siteInd_apply, ite_eq_right_iff]
            intro heq
            exact absurd (Subtype.ext heq.symm) (hno (l, l') (Finset.mem_univ _))

/-- **Case-1 counterexample to literal Eq. (4) and Lemma 1**: at `(3, 3, 3)` with the source
paper's literal signs `paperMu` and `paperNu`, $X_{L1}^0$ and $Z_{L0}^0$ intersect in the single
site $(1, 1, 0)$ and therefore anticommute. -/
theorem lemma1_literal_signs_counterexample :
    let litX := fun p : Fin 4 × Fin 3 =>
      sqXSingleVec (αx := 3) (αy := 3) (αz := 3)
        (baseGen 3 3 3 p.1 + (2 * p.2.val) • eyPlus) (paperMu p.1) 3
    let litZ := fun p : Fin 4 × Fin 3 =>
      sqZSingleVec (αx := 3) (αy := 3) (αz := 3)
        (baseGen 3 3 3 p.1 + (2 * p.2.val) • eyPlus) (paperNu p.1) 3
    litX (1, 0) ⬝ᵥ litZ (0, 0) = 1 ∧
    ¬ Commute (pauliXUnitary (litX (1, 0))) (pauliZUnitary (litZ (0, 0))) ∧
    ¬ IsLogicalQubitFamily (fun p => pauliXUnitary (litX p))
      (fun p => pauliZUnitary (litZ p)) := by
  intro litX litZ
  let Px (a : Fin 3 × Fin 3) : ChamonSite 3 3 3 :=
    baseGen 3 3 3 1 + (2 * 0) • eyPlus +
      a.1.val • ((1 : ℤ) • ezPlus + eyPlus) + a.2.val • ((1 : ℤ) • ezPlus + eyMinus)
  let Pz (b : Fin 3 × Fin 3) : ChamonSite 3 3 3 :=
    baseGen 3 3 3 0 + (2 * 0) • eyPlus +
      b.1.val • ((1 : ℤ) • exPlus + eyPlus) + b.2.val • ((1 : ℤ) • exPlus + eyMinus)
  have hdot : litX (1, 0) ⬝ᵥ litZ (0, 0) = 1 := by
    have hX : litX (1, 0) = ∑ a : Fin 3 × Fin 3, siteInd (Px a) := by
      funext d
      simp only [litX, sqXSingleVec_apply, paperMu_one, Finset.sum_apply, Px, Fin.val_zero]
      simp_rw [← Fintype.sum_prod_type']
    have hZ : litZ (0, 0) = ∑ b : Fin 3 × Fin 3, siteInd (Pz b) := by
      funext d
      simp only [litZ, sqZSingleVec_apply, paperNu_zero, Finset.sum_apply, Pz, Fin.val_zero]
      simp_rw [← Fintype.sum_prod_type']
    rw [hX, hZ, sum_dotProduct]
    have hpar : ∀ a : Fin 3 × Fin 3, siteParity (Px a) = 0 := fun a => by
      have h := siteParity_tiledSqX_pt (αx := 3) (αy := 3) (αz := 3) (α := 3)
        1 0 a.1 a.2 0 0 1 (Or.inl rfl)
      simpa [Px] using h
    have hterm : ∀ a b : Fin 3 × Fin 3,
        siteInd (Px a) ⬝ᵥ siteInd (Pz b) = if Px a = Pz b then (1 : ZMod 2) else 0 := fun a b => by
      rw [siteInd_dotProduct _ (hpar a), siteInd_apply]
    simp_rw [dotProduct_sum, hterm]
    have hsol : ∀ a b : Fin 3 × Fin 3,
        Px a = Pz b ↔ a = (0, 0) ∧ b = (1, 0) := by
      rintro ⟨lx, lx'⟩ ⟨lz, lz'⟩
      simp only [Px, Pz, baseGen_zero, baseGen_one, nsmul_chamonSite, zsmul_chamonSite,
        exPlus_def, eyPlus_def, eyMinus_def, ezPlus_def, Prod.mk.injEq]
      fin_cases lx <;> fin_cases lx' <;> fin_cases lz <;> fin_cases lz' <;> decide
    rw [Finset.sum_eq_single ((0, 0) : Fin 3 × Fin 3)]
    · rw [Finset.sum_eq_single ((1, 0) : Fin 3 × Fin 3)]
      · simp [hsol]
      · intro b _ hne; simp [hsol, hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro a _ hne
      exact Finset.sum_eq_zero fun b _ => by simp [hsol, hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hnc : ¬ Commute (pauliXUnitary (litX (1, 0))) (pauliZUnitary (litZ (0, 0))) := by
    rw [pauliXUnitary_def, pauliZUnitary_def, pauliHermUnitary_comm_iff, symplecticPairing_def,
      zero_dotProduct, add_zero, hdot]
    decide
  refine ⟨hdot, hnc, fun hfam => ?_⟩
  have hsp := hfam.symplecticPairing_XL_ZL (1, 0) (0, 0)
  have hne : ((1, 0) : Fin 4 × Fin 3) ≠ (0, 0) := by decide
  simp only [hne, ↓reduceIte, pauliXUnitary_def, pauliZUnitary_def,
    pauliSymplecticRepr_pauliHermUnitary, symplecticPairing_def, zero_dotProduct, add_zero,
    hdot] at hsp
  exact absurd hsp (by decide)

end

end Papers.arxiv_2303_05267

