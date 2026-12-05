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

public import Papers.arxiv_2303_05267.Model
public import Papers.arxiv_2303_05267.LogicalQubits
public import Papers.arxiv_2303_05267.SquareOperators
public import Papers.arxiv_2303_05267.EigenspaceDim

/-!
# Bravyi Eigenspace Dimension and Square-Operator Corollaries (`Section 2.2`, `Section 3.2`)

Completes the unconditional Bravyi eigenspace/codespace dimension formulas (`main.tex:268–269`)
and Corollaries 1–2 (`main.tex:407–445`) of Zhao, Wu, and Guo (`arXiv:2303.05267v1`), proved
under standard Lean axioms. Corollary 3 (`main.tex:448–456`) is in `HalfPlaneSquare.lean`.

## Main declarations
- `finrank_ker_chamonStabMap_eq_four_mul_gcd`, `finrank_stabilizerCodespace_chamon_eq`,
  `finrank_chamonEigenspace_eq_pow`: unconditional Bravyi dimension formulas.
- `rigidChainXVec`, `rigidChainZVec`, `rigidChainXOp`, `rigidChainZOp`,
  `tiledSqXVec_add_shift_eq_rigidChainXVec`, `tiledSqZVec_add_shift_eq_rigidChainZVec`,
  `pauliSymplecticWeight_rigidChainXVec`, `pauliSymplecticWeight_rigidChainZVec`,
  `corollary1_rigidChainX`, `corollary1_rigidChainZ`, `corollary1_rigidChainX_equal`,
  `corollary1_rigidChainZ_equal`: Corollary 1 (rigid diagonal chain logical operators).
- `tiledSqX_adjacent4_yz`, `tiledSqX_adjacent4_xy_mem_stabSpace`,
  `tiledSqX_adjacent4_zx_mem_stabSpace`, `tiledSqXOp_adjacent4`, `sqXSingle_adjacent4_equal`,
  `tiledSqZ_adjacent4_xy`, `tiledSqZ_adjacent4_yz_mem_stabSpace`,
  `tiledSqZ_adjacent4_zx_mem_stabSpace`, `tiledSqZOp_adjacent4`, `sqZSingle_adjacent4_equal`,
  `corollary2_untiled_counterexample`: Corollary 2 (adjacent four-square relations & untiled
  counterexample at `(2, 3, 5)`).
-/

namespace Papers.arxiv_2303_05267

open _root_.Matrix QuantumCode

public section

/-! ### Private arithmetic, telescoping, and $x \leftrightarrow z$ symmetry helpers -/

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide

private lemma nsmul_site {αx αy αz : ℕ} (k : ℕ) (p : ChamonSite αx αy αz) :
    k • p = ((k : ZMod (2 * αx)) * p.1, (k : ZMod (2 * αy)) * p.2.1,
      (k : ZMod (2 * αz)) * p.2.2) := by
  rcases p with ⟨x, y, z⟩; ext <;> simp [nsmul_eq_mul]

private lemma zsmul_site {αx αy αz : ℕ} (k : ℤ) (p : ChamonSite αx αy αz) :
    k • p = ((k : ZMod (2 * αx)) * p.1, (k : ZMod (2 * αy)) * p.2.1,
      (k : ZMod (2 * αz)) * p.2.2) := by
  rcases p with ⟨x, y, z⟩; ext <;> simp [zsmul_eq_mul]

private lemma sum_fin_telescope_zmod2 (n : ℕ) (f : ℕ → ZMod 2) :
    (∑ k : Fin n, (f k.val + f (k.val + 1))) = f 0 + f n := by
  induction n with
  | zero => simp [zmod2_add_self]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, add_assoc, ← add_assoc (f m), zmod2_add_self, zero_add]

private def finSuccEquiv (β : ℕ) [NeZero β] : Fin β ≃ Fin β where
  toFun k := ⟨(k.val + 1) % β, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne β))⟩
  invFun k := ⟨(k.val + β - 1) % β, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne β))⟩
  left_inv k := Fin.ext (by
    dsimp only; have hpos : 0 < β := Nat.pos_of_ne_zero (NeZero.ne β)
    by_cases hk : k.val + 1 < β
    · rw [Nat.mod_eq_of_lt hk, show k.val + 1 + β - 1 = β + k.val by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt k.isLt]
    · rw [show k.val + 1 = β by omega, Nat.mod_self, zero_add,
        Nat.mod_eq_of_lt (by omega : β - 1 < β)]; omega)
  right_inv k := Fin.ext (by
    dsimp only; have hpos : 0 < β := Nat.pos_of_ne_zero (NeZero.ne β)
    by_cases hk : k.val = 0
    · rw [hk, zero_add, Nat.mod_eq_of_lt (by omega : β - 1 < β),
        show β - 1 + 1 = β by omega, Nat.mod_self]
    · rw [show k.val + β - 1 = β + (k.val - 1) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega : k.val - 1 < β),
        show k.val - 1 + 1 = k.val by omega, Nat.mod_eq_of_lt k.isLt])

private lemma sum_fin_shift_zmod_pos {α β m : ℕ} [NeZero β] (h : β * α = m)
    (F : ZMod (2 * m) → ZMod 2) (b : ZMod (2 * m)) :
    (∑ k : Fin β, F (b + ((2 * k.val * α : ℕ) : ZMod (2 * m)) +
        ((2 * α : ℕ) : ZMod (2 * m)))) =
      ∑ k : Fin β, F (b + ((2 * k.val * α : ℕ) : ZMod (2 * m))) := by
  have h2m : ((2 * β * α : ℕ) : ZMod (2 * m)) = 0 := by
    rw [show 2 * β * α = 2 * m by rw [mul_assoc, h], ZMod.natCast_self]
  rw [← Equiv.sum_comp (finSuccEquiv β) (fun k => F (b + ((2 * k.val * α : ℕ) : ZMod (2 * m))))]
  refine Finset.sum_congr rfl fun k _ => congrArg F ?_
  simp only [finSuccEquiv, Equiv.coe_fn_mk]
  by_cases hk : k.val + 1 < β
  · rw [Nat.mod_eq_of_lt hk]; push_cast; ring
  · have hk' : k.val + 1 = β := by omega
    rw [hk', Nat.mod_self]
    have hcast := congrArg (fun t : ℕ => (t : ZMod (2 * m)))
      (show 2 * k.val * α + 2 * α = 2 * β * α by nlinarith)
    rw [h2m] at hcast; push_cast at hcast ⊢; linear_combination hcast

private lemma sum_fin_shift_zmod_mul {α β m : ℕ} [NeZero β] (h : β * α = m)
    (c : ℤ) (hc : c = 1 ∨ c = -1) (F : ZMod (2 * m) → ZMod 2) (b : ZMod (2 * m)) :
    (∑ k : Fin β, F (b + ((2 * k.val * α : ℕ) : ZMod (2 * m)) +
        ((2 * c * α : ℤ) : ZMod (2 * m)))) =
      ∑ k : Fin β, F (b + ((2 * k.val * α : ℕ) : ZMod (2 * m))) := by
  rcases hc with rfl | rfl
  · simpa [mul_one, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using
      sum_fin_shift_zmod_pos h F b
  · have hstep := sum_fin_shift_zmod_pos h F (b - ((2 * α : ℕ) : ZMod (2 * m)))
    calc (∑ k : Fin β, F (b + ((2 * k.val * α : ℕ) : ZMod (2 * m)) +
            ((2 * (-1 : ℤ) * α : ℤ) : ZMod (2 * m))))
        = ∑ k : Fin β, F (b - ((2 * α : ℕ) : ZMod (2 * m)) +
            ((2 * k.val * α : ℕ) : ZMod (2 * m))) :=
          Finset.sum_congr rfl fun k _ => congrArg F (by push_cast; ring)
      _ = ∑ k : Fin β, F (b - ((2 * α : ℕ) : ZMod (2 * m)) +
            ((2 * k.val * α : ℕ) : ZMod (2 * m)) + ((2 * α : ℕ) : ZMod (2 * m))) := hstep.symm
      _ = ∑ k : Fin β, F (b + ((2 * k.val * α : ℕ) : ZMod (2 * m))) :=
          Finset.sum_congr rfl fun k _ => congrArg F (by push_cast; ring)

/-- The reduced lattice dimensions $\beta_x, \beta_y, \beta_z$ are nonzero when $\alpha_x, \alpha_y,
$\alpha_z$ are nonzero. -/
theorem div_chamonGcd_neZero {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz] :
    NeZero (αx / chamonGcd αx αy αz) ∧ NeZero (αy / chamonGcd αx αy αz) ∧
      NeZero (αz / chamonGcd αx αy αz) := by
  refine ⟨⟨fun h => ?_⟩, ⟨fun h => ?_⟩, ⟨fun h => ?_⟩⟩
  · have := div_chamonGcd_mul_x αx αy αz; rw [h, zero_mul] at this; exact NeZero.ne αx this.symm
  · have := div_chamonGcd_mul_y αx αy αz; rw [h, zero_mul] at this; exact NeZero.ne αy this.symm
  · have := div_chamonGcd_mul_z αx αy αz; rw [h, zero_mul] at this; exact NeZero.ne αz this.symm

private lemma zmod_two_mul_fin_eq_iff {α β m : ℕ} [NeZero α] [NeZero m]
    (h : β * α = m) (q₁ q₂ : Fin β) :
    ((2 * q₁.val * α : ℕ) : ZMod (2 * m)) = ((2 * q₂.val * α : ℕ) : ZMod (2 * m)) ↔
      q₁ = q₂ := by
  have : NeZero (2 * m) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne m)⟩
  have hαpos : 0 < α := Nat.pos_of_ne_zero (NeZero.ne α)
  refine ⟨fun heq => ?_, fun heq => heq ▸ rfl⟩
  have hv := congrArg ZMod.val heq
  rw [ZMod.val_natCast, ZMod.val_natCast,
    Nat.mod_eq_of_lt (by rw [← h]; nlinarith [q₁.isLt]),
    Nat.mod_eq_of_lt (by rw [← h]; nlinarith [q₂.isLt])] at hv
  exact Fin.ext (by nlinarith)

/-- Injectivity of the block-and-offset decomposition `2 * q * α + c * k` in `ZMod (2 * m)` for
`β * α = m` and `c = ±1`. -/
theorem zmod_mul_add_inj {α β m : ℕ} [NeZero m]
    (h : β * α = m) (c : ℤ) (hc : c = 1 ∨ c = -1)
    {q₁ q₂ : Fin β} {k₁ k₂ : Fin (2 * α)}
    (heq : ((2 * q₁.val * α : ℕ) : ZMod (2 * m)) + ((c * k₁.val : ℤ) : ZMod (2 * m)) =
      ((2 * q₂.val * α : ℕ) : ZMod (2 * m)) + ((c * k₂.val : ℤ) : ZMod (2 * m))) :
    q₁ = q₂ ∧ k₁ = k₂ := by
  have : NeZero (2 * m) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne m)⟩
  have hlt : ∀ (q : Fin β) (k : Fin (2 * α)), 2 * q.val * α + k.val < 2 * m := fun q k => by
    have h2 : 2 * (q.val + 1) * α ≤ 2 * β * α :=
      Nat.mul_le_mul_right α (Nat.mul_le_mul_left 2 q.isLt)
    have h3 : 2 * (q.val + 1) * α = 2 * q.val * α + 2 * α := by ring
    have h2m : 2 * m = 2 * β * α := by rw [← h]; ring
    omega
  have hsplit : ∀ (q₁ q₂ : Fin β) (k₁ k₂ : Fin (2 * α)),
      2 * q₁.val * α + k₁.val = 2 * q₂.val * α + k₂.val → q₁ = q₂ ∧ k₁ = k₂ :=
    fun q₁ q₂ k₁ k₂ hv => by
    have hq : q₁.val = q₂.val := by
      by_contra hne; rcases lt_or_gt_of_ne hne with h1 | h2
      · have := Nat.mul_le_mul_right (2 * α) h1; nlinarith [k₁.isLt]
      · have := Nat.mul_le_mul_right (2 * α) h2; nlinarith [k₂.isLt]
    exact ⟨Fin.ext hq, Fin.ext (by nlinarith)⟩
  rcases hc with rfl | rfl
  · have hv := congrArg ZMod.val (show ((2 * q₁.val * α + k₁.val : ℕ) : ZMod (2 * m)) =
        ((2 * q₂.val * α + k₂.val : ℕ) : ZMod (2 * m)) by simpa [Nat.cast_add] using heq)
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hlt q₁ k₁),
      Nat.mod_eq_of_lt (hlt q₂ k₂)] at hv
    exact hsplit q₁ q₂ k₁ k₂ hv
  · have hv := congrArg ZMod.val (show ((2 * q₁.val * α + k₂.val : ℕ) : ZMod (2 * m)) =
        ((2 * q₂.val * α + k₁.val : ℕ) : ZMod (2 * m)) by
        push_cast at heq ⊢; linear_combination heq)
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hlt q₁ k₂),
      Nat.mod_eq_of_lt (hlt q₂ k₁)] at hv
    exact let ⟨hq, hk⟩ := hsplit q₁ q₂ k₂ k₁ hv; ⟨hq, hk.symm⟩

private lemma zmod_mul_add_eq_zero_iff {α β m : ℕ} [NeZero α] [NeZero β] [NeZero m]
    (h : β * α = m) (k : Fin β) (a : ℕ) (ha : a < 2 * α) (c : ℤ) (hc : c = 1 ∨ c = -1) :
    ((2 * k.val * α : ℕ) : ZMod (2 * m)) + ((c * a : ℤ) : ZMod (2 * m)) = 0 ↔
      k.val = 0 ∧ a = 0 := by
  have hβ0 : 0 < β := Nat.pos_of_ne_zero (NeZero.ne β)
  have hα0 : 0 < 2 * α := by have := Nat.pos_of_ne_zero (NeZero.ne α); omega
  refine ⟨fun heq => ?_, fun ⟨hk, ha0⟩ => by simp [hk, ha0]⟩
  have ⟨hk, ha0⟩ := zmod_mul_add_inj h c hc (q₁ := k) (q₂ := ⟨0, hβ0⟩)
    (k₁ := ⟨a, ha⟩) (k₂ := ⟨0, hα0⟩) (by simpa using heq)
  exact ⟨congrArg Fin.val hk, congrArg Fin.val ha0⟩

private lemma siteParity_even_shift {αx αy αz : ℕ} (μ : ℤ) (hμ : μ = 1 ∨ μ = -1) :
    siteParity (μ • (ezPlus : ChamonSite αx αy αz) + eyMinus) = 0 ∧
    siteParity (μ • (ezPlus : ChamonSite αx αy αz) + eyPlus) = 0 := by
  have h1 : ∀ {e₁ e₂ : ChamonSite αx αy αz},
      siteParity e₁ = 1 → siteParity e₂ = 1 → siteParity (μ • e₁ + e₂) = 0 := by
    intro e₁ e₂ h1 h2; rw [map_add, map_zsmul, h1, h2]; rcases hμ with rfl | rfl <;> decide
  exact ⟨h1 siteParity_ezPlus siteParity_eyMinus, h1 siteParity_ezPlus siteParity_eyPlus⟩

private lemma siteParity_two_nsmul {αx αy αz : ℕ} (k : ℕ) (p : ChamonSite αx αy αz) :
    siteParity ((2 * k) • p) = 0 := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [map_nsmul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, h2, zero_mul, zero_mul]

private lemma sum_fin_two_mul {α : ℕ} (f : ℕ → ZMod 2) :
    (∑ k : Fin (2 * α), f k.val) = (∑ l : Fin α, f l.val) + (∑ l : Fin α, f (α + l.val)) := by
  let e : Fin (2 * α) ≃ Fin α ⊕ Fin α := (finCongr (two_mul α)).trans finSumFinEquiv.symm
  rw [← Equiv.sum_comp e.symm, Fintype.sum_sum_type]
  rfl

private lemma sum_fin_shift_one {n : ℕ} [NeZero n] (f : ℕ → ZMod 2) (hf : f n = f 0) :
    (∑ k : Fin n, f (k.val + 1)) = ∑ k : Fin n, f k.val := by
  rw [← Equiv.sum_comp (finSuccEquiv n) (fun k : Fin n => f k.val)]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [finSuccEquiv, Equiv.coe_fn_mk]
  by_cases hk : k.val + 1 < n
  · rw [Nat.mod_eq_of_lt hk]
  · rw [show k.val + 1 = n by omega, Nat.mod_self, hf]

/-! ### $x \leftrightarrow z$ lattice-swap symmetry bridge -/

/-- Additive equivalence swapping the $x$- and $z$-coordinates of the Chamon lattice. -/
def swapXZ {αx αy αz : ℕ} : ChamonSite αx αy αz ≃+ ChamonSite αz αy αx where
  toFun p := (p.2.2, p.2.1, p.1); invFun p := (p.2.2, p.2.1, p.1)
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl

/-- `swapXZ` preserves `siteParity`. -/
theorem siteParity_swapXZ {αx αy αz : ℕ} (p : ChamonSite αx αy αz) :
    siteParity (swapXZ p) = siteParity p := by
  rcases p with ⟨x, y, z⟩; simp only [swapXZ, AddEquiv.coe_mk, Equiv.coe_fn_mk, siteParity_mk]; ring

/-- Restriction of `swapXZ` to data-qubit sites. -/
def swapXZData {αx αy αz : ℕ} : ChamonData αx αy αz ≃ ChamonData αz αy αx where
  toFun d := ⟨swapXZ d.1, (siteParity_swapXZ d.1).trans d.2⟩
  invFun d := ⟨swapXZ d.1, (siteParity_swapXZ d.1).trans d.2⟩
  left_inv _ := Subtype.ext rfl; right_inv _ := Subtype.ext rfl

/-- Restriction of `swapXZ` to stabilizer sites. -/
def swapXZStab {αx αy αz : ℕ} : ChamonStabSite αx αy αz ≃ ChamonStabSite αz αy αx where
  toFun s := ⟨swapXZ s.1, (siteParity_swapXZ s.1).trans s.2⟩
  invFun s := ⟨swapXZ s.1, (siteParity_swapXZ s.1).trans s.2⟩
  left_inv _ := Subtype.ext rfl; right_inv _ := Subtype.ext rfl

/-- Action of `swapXZ` on the six unit lattice steps. -/
theorem swapXZ_steps {αx αy αz : ℕ} :
    swapXZ (exPlus : ChamonSite αx αy αz) = ezPlus ∧
    swapXZ (exMinus : ChamonSite αx αy αz) = ezMinus ∧
    swapXZ (eyPlus : ChamonSite αx αy αz) = eyPlus ∧
    swapXZ (eyMinus : ChamonSite αx αy αz) = eyMinus ∧
    swapXZ (ezPlus : ChamonSite αx αy αz) = exPlus ∧
    swapXZ (ezMinus : ChamonSite αx αy αz) = exMinus := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    ext <;> simp [swapXZ, exPlus_def, exMinus_def, eyPlus_def, eyMinus_def, ezPlus_def, ezMinus_def]

private lemma siteInd_swapXZ {αx αy αz : ℕ} (p : ChamonSite αx αy αz) (d : ChamonData αx αy αz) :
    siteInd (swapXZ p) (swapXZData d) = siteInd p d := by
  simp only [siteInd_apply, swapXZData, Equiv.coe_fn_mk, swapXZ.injective.eq_iff]

/-- Tiled square $Z$ vectors correspond to tiled square $X$ vectors under `swapXZ`. -/
theorem tiledSqZVec_eq_swapXZ {αx αy αz : ℕ} (g : ChamonSite αx αy αz) (ν : ℤ)
    (α βy βx : ℕ) (d : ChamonData αx αy αz) :
    tiledSqZVec g ν α βy βx d = tiledSqXVec (swapXZ g) ν α βy βx (swapXZData d) := by
  simp only [tiledSqZVec_apply, tiledSqXVec_apply, sqZSingleVec_apply, sqXSingleVec_apply]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [← siteInd_swapXZ]
  simp only [map_add, map_nsmul, map_zsmul, swapXZ_steps.1, swapXZ_steps.2.2.1,
    swapXZ_steps.2.2.2.1]

/-- Half-plane $Z$ vectors correspond to half-plane $X$ vectors under `swapXZ`. -/
theorem halfPlaneZVecAt_eq_swapXZ {αx αy αz : ℕ} (g : ChamonSite αx αy αz)
    (d : ChamonData αx αy αz) :
    halfPlaneZVecAt g d = halfPlaneXVecAt (swapXZ g) (swapXZData d) := by
  simp [halfPlaneZVecAt_apply, halfPlaneXVecAt_apply, swapXZ, swapXZData]

/-- Pulling back a stabilizer vector across `swapXZ` while swapping $X$/$Z$ components preserves
membership in `chamonStabSpace`. -/
theorem mem_chamonStabSpace_swapXZ {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    {a b : ChamonData αz αy αx → ZMod 2} (h : (a, b) ∈ chamonStabSpace αz αy αx) :
    (fun d => b (swapXZData d), fun d => a (swapXZData d)) ∈ chamonStabSpace αx αy αz := by
  rw [chamonStabSpace_def] at h ⊢; obtain ⟨f, hf⟩ := h
  have hs : ∀ (s : ChamonStabSite αx αy αz) (d : ChamonData αx αy αz) (e : ChamonSite αx αy αz),
      siteInd (s.1 + e) d = siteInd ((swapXZStab s).1 + swapXZ e) (swapXZData d) :=
    fun _ _ _ => by rw [← siteInd_swapXZ, map_add]; rfl
  refine ⟨fun s => f (swapXZStab s), Prod.ext (funext fun d => ?_) (funext fun d => ?_)⟩
  · have h2 := congrFun (congrArg Prod.snd hf) (swapXZData d)
    dsimp only at h2 ⊢; rw [← h2]
    simp only [chamonStabMap_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    conv_rhs => rw [← Equiv.sum_comp swapXZStab]
    refine Finset.sum_congr rfl fun s _ => congrArg (f (swapXZStab s) * ·) ?_
    simp only [stabXVec_apply, stabZVec_apply, hs, swapXZ_steps.1, swapXZ_steps.2.1,
      swapXZ_steps.2.2.1, swapXZ_steps.2.2.2.1]; ring
  · have h1 := congrFun (congrArg Prod.fst hf) (swapXZData d)
    dsimp only at h1 ⊢; rw [← h1]
    simp only [chamonStabMap_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    conv_rhs => rw [← Equiv.sum_comp swapXZStab]
    refine Finset.sum_congr rfl fun s _ => congrArg (f (swapXZStab s) * ·) ?_
    simp only [stabXVec_apply, stabZVec_apply, hs, swapXZ_steps.2.2.1, swapXZ_steps.2.2.2.1,
      swapXZ_steps.2.2.2.2.1, swapXZ_steps.2.2.2.2.2]; ring

/-! ### Section 1: Unconditional Bravyi Eigenspace and Codespace Dimension (`main.tex:268-269`) -/

private lemma finrank_ker_ge_of_odd_y (αx αy αz : ℕ) [NeZero αx] [NeZero αy] [NeZero αz]
    (hodd : Odd (αy / chamonGcd αx αy αz)) :
    4 * chamonGcd αx αy αz ≤
      Module.finrank (ZMod 2) (LinearMap.ker (chamonStabMap αx αy αz)) := by
  obtain ⟨hβx, hβy, hβz⟩ := div_chamonGcd_neZero (αx := αx) (αy := αy) (αz := αz)
  have hfam := theorem2_general_logicalQubits (αx := αx) (αy := αy) (αz := αz) hodd
  let e : Fin (4 * chamonGcd αx αy αz) ≃ Fin 4 × Fin (chamonGcd αx αy αz) := finProdFinEquiv.symm
  refine le_finrank_ker_chamonStabMap_of_canonicalPairs
    (fun k => squareXVec (αx := αx) (αy := αy) (αz := αz) (e k)) (fun _ => 0) (fun _ => 0)
    (fun k => squareZVec (αx := αx) (αy := αy) (αz := αz) (e k)) ?_ ?_
    (fun _ _ => by simp [symplecticPairing_def]) (fun _ _ => by simp [symplecticPairing_def]) ?_
  · intro k s; rw [squareXVec_def]
    exact symplecticPairing_stab_tiledSqX (div_chamonGcd_mul_y αx αy αz)
      (div_chamonGcd_mul_z αx αy αz) _ _ (repairedMu_pm_one (e k).1) s
  · intro k s; rw [squareZVec_def]
    exact symplecticPairing_stab_tiledSqZ (div_chamonGcd_mul_y αx αy αz)
      (div_chamonGcd_mul_x αx αy αz) _ _ (repairedNu_pm_one (e k).1) s
  · intro k l
    simpa [squareXOp_def, squareZOp_def, pauliXUnitary_def, pauliZUnitary_def,
      e.injective.eq_iff] using hfam.symplecticPairing_XL_ZL (e k) (e l)

private lemma finrank_ker_ge (αx αy αz : ℕ) [NeZero αx] [NeZero αy] [NeZero αz] :
    4 * chamonGcd αx αy αz ≤
      Module.finrank (ZMod 2) (LinearMap.ker (chamonStabMap αx αy αz)) := by
  have hodd : Odd (αx / chamonGcd αx αy αz) ∨ Odd (αy / chamonGcd αx αy αz) ∨
      Odd (αz / chamonGcd αx αy αz) := by
    by_contra h; push Not at h; obtain ⟨hx, hy, hz⟩ := h
    obtain ⟨ax, hax⟩ := hx; obtain ⟨ay, hay⟩ := hy; obtain ⟨az, haz⟩ := hz
    set α := chamonGcd αx αy αz
    have hd : ∀ {m k : ℕ}, m / α = k + k → (m / α) * α = m → 2 * α ∣ m := fun {m k} hm hmul =>
      ⟨k, by rw [← hmul, hm]; ring⟩
    have hdvd : 2 * α ∣ chamonGcd αx αy αz := by
      rw [chamonGcd_def]
      exact Nat.dvd_gcd
        (Nat.dvd_gcd (hd hax (div_chamonGcd_mul_x αx αy αz))
          (hd hay (div_chamonGcd_mul_y αx αy αz)))
        (hd haz (div_chamonGcd_mul_z αx αy αz))
    have hle := Nat.le_of_dvd (chamonGcd_pos αx αy αz) hdvd
    have hpos := chamonGcd_pos αx αy αz; omega
  rcases hodd with hx | hy | hz
  · have hg : chamonGcd αy αx αz = chamonGcd αx αy αz := by simp [chamonGcd_def, Nat.gcd_comm]
    rw [finrank_ker_chamonStabMap_swap_xy αx αy αz, ← hg]
    exact finrank_ker_ge_of_odd_y αy αx αz (by rwa [hg])
  · exact finrank_ker_ge_of_odd_y αx αy αz hy
  · have hg : chamonGcd αx αz αy = chamonGcd αx αy αz := by
      simp [chamonGcd_def, Nat.gcd_right_comm]
    rw [finrank_ker_chamonStabMap_swap_yz αx αy αz, ← hg]
    exact finrank_ker_ge_of_odd_y αx αz αy (by rwa [hg])

/-- **Unconditional stabilizer kernel dimension**: for all positive $\alpha_x, \alpha_y, \alpha_z$,
$\dim_{\mathbb{F}_2} \ker(\mathrm{chamonStabMap}) = 4\gcd(\alpha_x, \alpha_y, \alpha_z)$. -/
theorem finrank_ker_chamonStabMap_eq_four_mul_gcd (αx αy αz : ℕ)
    [NeZero αx] [NeZero αy] [NeZero αz] :
    Module.finrank (ZMod 2) (LinearMap.ker (chamonStabMap αx αy αz)) =
      4 * chamonGcd αx αy αz := by
  rw [chamonGcd_def]
  exact finrank_ker_chamonStabMap_eq αx αy αz (by rw [← chamonGcd_def]; exact finrank_ker_ge ..)

/-- **Unconditional Bravyi codespace dimension formula** (`main.tex:268-269`):
$\dim_{\mathbb{C}} \mathcal{C}(\mathcal{S}_{\mathcal{D}}) = 2^{4\alpha}$ for all positive sizes. -/
theorem finrank_stabilizerCodespace_chamon_eq (αx αy αz : ℕ)
    [NeZero αx] [NeZero αy] [NeZero αz] :
    Module.finrank ℂ (stabilizerCodespace (chamonStabilizer αx αy αz)) =
      2 ^ (4 * chamonGcd αx αy αz) := by
  rw [chamonGcd_def]
  exact finrank_stabilizerCodespace_chamon αx αy αz (by
    rw [← chamonGcd_def]; exact finrank_ker_ge ..)

/-- **Unconditional Bravyi eigenspace dimension formula** (`main.tex:268-269`):
$\dim_{\mathbb{C}} \mathcal{E}_r = 2^{4\alpha}$ for all positive sizes and realizable syndromes. -/
theorem finrank_chamonEigenspace_eq_pow (αx αy αz : ℕ)
    [NeZero αx] [NeZero αy] [NeZero αz] (a₀ b₀ : ChamonData αx αy αz → ZMod 2) :
    Module.finrank ℂ (chamonEigenspace (fun s =>
        (-1 : ℂ) ^ (symplecticPairing (stabXVec s) (stabZVec s) a₀ b₀).val)) =
      2 ^ (4 * chamonGcd αx αy αz) := by
  rw [chamonGcd_def]
  exact finrank_chamonEigenspace_eq αx αy αz (by
    rw [← chamonGcd_def]; exact finrank_ker_ge ..) a₀ b₀

/-! ### Section 2: Corollary 1 — Rigid Chain Logical Operators (`main.tex:407-416`) -/

/-- Rigid diagonal $X$-chain indicator vector of length $2\beta_y\beta_z\alpha$. -/
def rigidChainXVec {αx αy αz : ℕ} (g : ChamonSite αx αy αz) (μ : ℤ) (α βy βz : ℕ)
    (d : ChamonData αx αy αz) : ZMod 2 :=
  ∑ qy : Fin βy, ∑ qz : Fin βz, ∑ k : Fin (2 * α),
    siteInd (g + (2 * qy.val * α) • eyPlus + (2 * qz.val * α) • ezPlus +
      k.val • (μ • ezPlus + eyMinus)) d

/-- Rigid diagonal $Z$-chain indicator vector of length $2\beta_y\beta_x\alpha$. -/
def rigidChainZVec {αx αy αz : ℕ} (g : ChamonSite αx αy αz) (ν : ℤ) (α βy βx : ℕ)
    (d : ChamonData αx αy αz) : ZMod 2 :=
  ∑ qy : Fin βy, ∑ qx : Fin βx, ∑ k : Fin (2 * α),
    siteInd (g + (2 * qy.val * α) • eyPlus + (2 * qx.val * α) • exPlus +
      k.val • (ν • exPlus + eyMinus)) d

@[simp] theorem rigidChainXVec_apply {αx αy αz : ℕ} (g : ChamonSite αx αy αz) (μ : ℤ)
    (α βy βz : ℕ) (d : ChamonData αx αy αz) :
    rigidChainXVec g μ α βy βz d = ∑ qy : Fin βy, ∑ qz : Fin βz, ∑ k : Fin (2 * α),
      siteInd (g + (2 * qy.val * α) • eyPlus + (2 * qz.val * α) • ezPlus +
        k.val • (μ • ezPlus + eyMinus)) d := by rfl

@[simp] theorem rigidChainZVec_apply {αx αy αz : ℕ} (g : ChamonSite αx αy αz) (ν : ℤ)
    (α βy βx : ℕ) (d : ChamonData αx αy αz) :
    rigidChainZVec g ν α βy βx d = ∑ qy : Fin βy, ∑ qx : Fin βx, ∑ k : Fin (2 * α),
      siteInd (g + (2 * qy.val * α) • eyPlus + (2 * qx.val * α) • exPlus +
        k.val • (ν • exPlus + eyMinus)) d := by rfl

/-- Rigid diagonal $X$-chain Pauli operator in `Matrix.pauliGroup`. -/
noncomputable def rigidChainXOp {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (g : ChamonSite αx αy αz) (μ : ℤ) (α βy βz : ℕ) :
    Matrix.pauliGroup (ChamonData αx αy αz) := pauliXUnitary (rigidChainXVec g μ α βy βz)

/-- Rigid diagonal $Z$-chain Pauli operator in `Matrix.pauliGroup`. -/
noncomputable def rigidChainZOp {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (g : ChamonSite αx αy αz) (ν : ℤ) (α βy βx : ℕ) :
    Matrix.pauliGroup (ChamonData αx αy αz) := pauliZUnitary (rigidChainZVec g ν α βy βx)

theorem rigidChainXOp_def {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (g : ChamonSite αx αy αz) (μ : ℤ) (α βy βz : ℕ) :
    rigidChainXOp g μ α βy βz = pauliXUnitary (rigidChainXVec g μ α βy βz) := by rfl

theorem rigidChainZOp_def {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (g : ChamonSite αx αy αz) (ν : ℤ) (α βy βx : ℕ) :
    rigidChainZOp g ν α βy βx = pauliZUnitary (rigidChainZVec g ν α βy βx) := by rfl

private lemma rigidChainZVec_eq_swapXZ {αx αy αz : ℕ} (g : ChamonSite αx αy αz) (ν : ℤ)
    (α βy βx : ℕ) (d : ChamonData αx αy αz) :
    rigidChainZVec g ν α βy βx d = rigidChainXVec (swapXZ g) ν α βy βx (swapXZData d) := by
  simp only [rigidChainZVec_apply, rigidChainXVec_apply]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => ?_
  rw [← siteInd_swapXZ]
  simp only [map_add, map_nsmul, map_zsmul, swapXZ_steps.1, swapXZ_steps.2.2.1,
    swapXZ_steps.2.2.2.1]

/-- Telescoping identity (`eq_31`, `main.tex:408-412`) for $X$ tiled squares. -/
theorem tiledSqXVec_add_shift_eq_rigidChainXVec {αx αy αz α βy βz : ℕ}
    [NeZero βy] (hαy : βy * α = αy) (g : ChamonSite αx αy αz) (μ : ℤ) :
    tiledSqXVec g μ α βy βz + tiledSqXVec (g + (μ • ezPlus + eyPlus)) μ α βy βz =
      rigidChainXVec g μ α βy βz := by
  funext d
  let v₁ : ChamonSite αx αy αz := μ • ezPlus + eyPlus
  let v₂ : ChamonSite αx αy αz := μ • ezPlus + eyMinus
  simp only [Pi.add_apply, tiledSqXVec_apply, sqXSingleVec_apply, rigidChainXVec_apply]
  simp_rw [← Finset.sum_add_distrib]
  have htel : ∀ (qy : Fin βy) (qz : Fin βz),
      (∑ l : Fin α, ∑ l' : Fin α, (siteInd (g + (2 * qy.val * α) • eyPlus +
          (2 * qz.val * α) • ezPlus + l.val • v₁ + l'.val • v₂) d +
        siteInd (g + v₁ + (2 * qy.val * α) • eyPlus + (2 * qz.val * α) • ezPlus +
          l.val • v₁ + l'.val • v₂) d)) =
      (∑ l' : Fin α, siteInd (g + (2 * qy.val * α) • eyPlus +
          (2 * qz.val * α) • ezPlus + l'.val • v₂) d) +
      (∑ l' : Fin α, siteInd (g + (2 * qy.val * α) • eyPlus +
          (2 * qz.val * α) • ezPlus + α • v₁ + l'.val • v₂) d) := fun qy qz => by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l' _ => ?_
    simp_rw [show ∀ l : Fin α, g + v₁ + (2 * qy.val * α) • eyPlus + (2 * qz.val * α) • ezPlus +
        l.val • v₁ + l'.val • v₂ = g + (2 * qy.val * α) • eyPlus + (2 * qz.val * α) • ezPlus +
        (l.val + 1) • v₁ + l'.val • v₂ from fun _ => by rw [add_nsmul, one_nsmul]; abel]
    have h := sum_fin_telescope_zmod2 α (fun k =>
      siteInd (g + (2 * qy.val * α) • eyPlus + (2 * qz.val * α) • ezPlus +
        k • v₁ + l'.val • v₂) d)
    simp only [zero_nsmul, add_zero] at h
    exact h
  dsimp only [v₁, v₂] at htel
  simp_rw [htel, Finset.sum_add_distrib]
  have htail :
      (∑ qy : Fin βy, ∑ qz : Fin βz, ∑ l' : Fin α, siteInd (g + (2 * qy.val * α) • eyPlus +
        (2 * qz.val * α) • ezPlus + α • v₁ + l'.val • v₂) d) =
      ∑ qy : Fin βy, ∑ qz : Fin βz, ∑ l' : Fin α, siteInd (g + (2 * qy.val * α) • eyPlus +
        (2 * qz.val * α) • ezPlus + (α + l'.val) • v₂) d := by
    rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun qz _ => ?_
    rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l' _ => ?_
    set base := g + (2 * qz.val * α) • ezPlus + (α + l'.val) • v₂
    have h1 : ∀ qy : Fin βy, g + (2 * qy.val * α) • eyPlus + (2 * qz.val * α) • ezPlus +
        α • v₁ + l'.val • v₂ = (base.1, base.2.1 + ((2 * qy.val * α : ℕ) : ZMod (2 * αy)) +
        ((2 * (1 : ℤ) * α : ℤ) : ZMod (2 * αy)), base.2.2) := fun qy => by
      ext <;> simp only [base, v₁, v₂, nsmul_site, zsmul_site, eyPlus_def, eyMinus_def, ezPlus_def,
        Prod.fst_add, Prod.snd_add] <;> push_cast <;> ring
    have h2 : ∀ qy : Fin βy, g + (2 * qy.val * α) • eyPlus + (2 * qz.val * α) • ezPlus +
        (α + l'.val) • v₂ = (base.1, base.2.1 + ((2 * qy.val * α : ℕ) : ZMod (2 * αy)),
        base.2.2) := fun qy => by
      ext <;> simp only [base, v₂, nsmul_site, zsmul_site, eyPlus_def, eyMinus_def, ezPlus_def,
        Prod.fst_add, Prod.snd_add] <;> push_cast <;> ring
    simp_rw [h1, h2]
    exact sum_fin_shift_zmod_mul hαy 1 (Or.inl rfl)
      (fun y => siteInd (base.1, y, base.2.2) d) base.2.1
  rw [htail, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun qy _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun qz _ => (sum_fin_two_mul fun k =>
    siteInd (g + (2 * qy.val * α) • eyPlus + (2 * qz.val * α) • ezPlus + k • v₂) d).symm

/-- Telescoping identity for $Z$ tiled squares. -/
theorem tiledSqZVec_add_shift_eq_rigidChainZVec {αx αy αz α βy βx : ℕ}
    [NeZero βy] (hαy : βy * α = αy) (g : ChamonSite αx αy αz) (ν : ℤ) :
    tiledSqZVec g ν α βy βx + tiledSqZVec (g + (ν • exPlus + eyPlus)) ν α βy βx =
      rigidChainZVec g ν α βy βx := by
  funext d
  simp only [Pi.add_apply, tiledSqZVec_eq_swapXZ, rigidChainZVec_eq_swapXZ, map_add, map_zsmul,
    swapXZ_steps.1, swapXZ_steps.2.2.1]
  exact congrFun (tiledSqXVec_add_shift_eq_rigidChainXVec hαy (swapXZ g) ν (βz := βx))
    (swapXZData d)

/-- Shift invariance of `rigidChainXVec` along $\mu e_z^+ + e_y^-$. -/
theorem rigidChainXVec_shift {αx αy αz α βy βz : ℕ} [NeZero α] [NeZero βy] [NeZero βz]
    (hαy : βy * α = αy) (hαz : βz * α = αz) (g : ChamonSite αx αy αz)
    (μ : ℤ) (hμ : μ = 1 ∨ μ = -1) :
    rigidChainXVec (g + (μ • ezPlus + eyMinus)) μ α βy βz = rigidChainXVec g μ α βy βz := by
  have : NeZero (2 * α) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne α)⟩
  let v₂ : ChamonSite αx αy αz := μ • ezPlus + eyMinus
  funext d; simp only [rigidChainXVec_apply]
  have hsh : ∀ (qy : Fin βy) (qz : Fin βz) (k : Fin (2 * α)),
      g + v₂ + (2 * qy.val * α) • eyPlus + (2 * qz.val * α) • ezPlus + k.val • v₂ =
        g + (2 * qy.val * α) • eyPlus + (2 * qz.val * α) • ezPlus + (k.val + 1) • v₂ :=
    fun _ _ _ => by rw [add_nsmul, one_nsmul]; abel
  dsimp only [v₂] at hsh
  simp_rw [hsh]
  have hswap : ∀ (F : Fin βy → Fin βz → Fin (2 * α) → ZMod 2),
      (∑ qy, ∑ qz, ∑ k, F qy qz k) = ∑ k, ∑ qy, ∑ qz, F qy qz k := fun F => by
    conv_lhs => arg 2; ext qy; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [hswap, hswap]
  refine sum_fin_shift_one (fun m => ∑ qy : Fin βy, ∑ qz : Fin βz,
    siteInd (g + (2 * qy.val * α) • eyPlus + (2 * qz.val * α) • ezPlus + m • v₂) d) ?_
  have hz_step :
      (∑ qy : Fin βy, ∑ qz : Fin βz,
        siteInd (g + (2 * qy.val * α) • eyPlus + (2 * qz.val * α) • ezPlus + (2 * α) • v₂) d) =
      ∑ qy : Fin βy, ∑ qz : Fin βz,
        siteInd (g + (2 * qy.val * α) • eyPlus + (2 * qz.val * α) • ezPlus +
          (2 * α) • eyMinus) d := by
    refine Finset.sum_congr rfl fun qy _ => ?_
    set b := g + (2 * qy.val * α) • eyPlus + (2 * α) • eyMinus
    simp_rw [show ∀ qz : Fin βz, g + (2 * qy.val * α) • eyPlus + (2 * qz.val * α) • ezPlus +
        (2 * α) • v₂ = (b.1, b.2.1, b.2.2 + ((2 * qz.val * α : ℕ) : ZMod (2 * αz)) +
        ((2 * μ * α : ℤ) : ZMod (2 * αz))) from fun qz => by
      ext <;> simp only [b, v₂, nsmul_site, zsmul_site, eyPlus_def, eyMinus_def, ezPlus_def,
        Prod.fst_add, Prod.snd_add] <;> push_cast <;> ring,
      show ∀ qz : Fin βz, g + (2 * qy.val * α) • eyPlus + (2 * qz.val * α) • ezPlus +
        (2 * α) • eyMinus = (b.1, b.2.1, b.2.2 + ((2 * qz.val * α : ℕ) : ZMod (2 * αz))) from
      fun qz => by
        ext <;> simp only [b, nsmul_site, eyPlus_def, eyMinus_def, ezPlus_def,
          Prod.fst_add, Prod.snd_add] <;> push_cast <;> ring]
    exact sum_fin_shift_zmod_mul hαz μ hμ (fun z => siteInd (b.1, b.2.1, z) d) b.2.2
  rw [hz_step, Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun qz _ => ?_
  set b := g + (2 * qz.val * α) • ezPlus
  simp_rw [show ∀ qy : Fin βy, g + (2 * qy.val * α) • eyPlus + (2 * qz.val * α) • ezPlus +
      (2 * α) • eyMinus = (b.1, b.2.1 + ((2 * qy.val * α : ℕ) : ZMod (2 * αy)) +
      ((2 * (-1 : ℤ) * α : ℤ) : ZMod (2 * αy)), b.2.2) from fun qy => by
    ext <;> simp only [b, nsmul_site, eyPlus_def, eyMinus_def, ezPlus_def, Prod.fst_add,
      Prod.snd_add] <;> push_cast <;> ring,
    show ∀ qy : Fin βy, g + (2 * qy.val * α) • eyPlus + (2 * qz.val * α) • ezPlus + 0 • v₂ =
      (b.1, b.2.1 + ((2 * qy.val * α : ℕ) : ZMod (2 * αy)), b.2.2) from fun qy => by
    ext <;> simp only [b, zero_nsmul, add_zero, nsmul_site, eyPlus_def, ezPlus_def, Prod.fst_add,
      Prod.snd_add] <;> push_cast <;> ring]
  exact sum_fin_shift_zmod_mul hαy (-1) (Or.inr rfl) (fun y => siteInd (b.1, y, b.2.2) d) b.2.1

/-- Shift invariance of `rigidChainZVec` along $\nu e_x^+ + e_y^-$. -/
theorem rigidChainZVec_shift {αx αy αz α βy βx : ℕ} [NeZero α] [NeZero βy] [NeZero βx]
    (hαy : βy * α = αy) (hαx : βx * α = αx) (g : ChamonSite αx αy αz)
    (ν : ℤ) (hν : ν = 1 ∨ ν = -1) :
    rigidChainZVec (g + (ν • exPlus + eyMinus)) ν α βy βx = rigidChainZVec g ν α βy βx := by
  funext d
  simp only [rigidChainZVec_eq_swapXZ, map_add, map_zsmul, swapXZ_steps.1, swapXZ_steps.2.2.2.1]
  exact congrFun (rigidChainXVec_shift hαy hαx (swapXZ g) ν hν) (swapXZData d)

/-- Exact symplectic weight of `rigidChainXVec`: all $2\beta_y\beta_z\alpha$ sites are distinct. -/
theorem pauliSymplecticWeight_rigidChainXVec {αx αy αz α βy βz : ℕ}
    [NeZero αx] [NeZero αy] [NeZero αz] [NeZero α]
    (hαy : βy * α = αy) (hαz : βz * α = αz) (g : ChamonSite αx αy αz) (hg : siteParity g = 0)
    (μ : ℤ) (hμ : μ = 1 ∨ μ = -1) :
    pauliSymplecticWeight (rigidChainXVec g μ α βy βz) 0 = 2 * βy * βz * α := by
  let P (p : Fin βy × Fin βz × Fin (2 * α)) : ChamonSite αx αy αz :=
    g + (2 * p.1.val * α) • eyPlus + (2 * p.2.1.val * α) • ezPlus +
      p.2.2.val • (μ • ezPlus + eyMinus)
  have hpar : ∀ p, siteParity (P p) = 0 := fun p => by
    simp only [P, map_add, hg, zero_add]
    rw [show 2 * p.1.val * α = 2 * (p.1.val * α) by ring,
      show 2 * p.2.1.val * α = 2 * (p.2.1.val * α) by ring, siteParity_two_nsmul,
      siteParity_two_nsmul, zero_add, zero_add, map_nsmul,
      (siteParity_even_shift (αx := αx) (αy := αy) (αz := αz) μ hμ).1, smul_zero]
  have hinj : Function.Injective P := by
    rintro ⟨qy₁, qz₁, k₁⟩ ⟨qy₂, qz₂, k₂⟩ heq
    have hz := congrArg (fun q => q.2.2) heq; have hy := congrArg (fun q => q.2.1) heq
    simp only [P, nsmul_site, zsmul_site, eyPlus_def, eyMinus_def, ezPlus_def, Prod.fst_add,
      Prod.snd_add, mul_zero, mul_one, add_zero, zero_add] at hy hz
    obtain ⟨hqz, hk⟩ := zmod_mul_add_inj hαz μ hμ (q₁ := qz₁) (q₂ := qz₂) (k₁ := k₁) (k₂ := k₂)
      (by push_cast at hz ⊢; linear_combination hz)
    subst hqz; subst hk
    exact Prod.ext ((zmod_two_mul_fin_eq_iff hαy qy₁ qy₂).mp (by linear_combination hy)) rfl
  rw [pauliSymplecticWeight_def]; symm
  calc 2 * βy * βz * α = (Finset.univ : Finset (Fin βy × Fin βz × Fin (2 * α))).card := by
        simp [Fintype.card_prod]; ring
    _ = (Finset.univ.filter fun d : ChamonData αx αy αz =>
          rigidChainXVec g μ α βy βz d ≠ 0 ∨ (0 : ZMod 2) ≠ 0).card := by
        refine Finset.card_bij (fun p _ => ⟨P p, hpar p⟩) ?_
          (fun _ _ _ _ h => hinj (congrArg Subtype.val h)) ?_
        · intro p _; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ?_⟩
          have hsum : rigidChainXVec g μ α βy βz ⟨P p, hpar p⟩ = 1 := by
            rw [rigidChainXVec_apply]
            have hflat : (∑ qy, ∑ qz, ∑ k, siteInd (P (qy, qz, k)) ⟨P p, hpar p⟩) =
                ∑ q, siteInd (P q) ⟨P p, hpar p⟩ := by simp_rw [← Fintype.sum_prod_type']
            change (∑ qy, ∑ qz, ∑ k, siteInd (P (qy, qz, k)) ⟨P p, hpar p⟩) = 1
            rw [hflat, Finset.sum_eq_single p]
            · simp [siteInd_apply]
            · intro q _ hne
              rw [siteInd_apply, ite_eq_right_iff]
              intro heq; exact (hne (hinj heq.symm)).elim
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [hsum]; decide
        · intro d hd
          have hne := ((Finset.mem_filter.mp hd).2).resolve_right (by decide)
          rw [rigidChainXVec_apply] at hne; by_contra hno; push Not at hno; apply hne
          exact Finset.sum_eq_zero fun qy _ => Finset.sum_eq_zero fun qz _ =>
            Finset.sum_eq_zero fun k _ => by
              simp only [siteInd_apply, ite_eq_right_iff]
              intro heq; exact absurd (Subtype.ext heq.symm) (hno (qy, qz, k) (Finset.mem_univ _))

/-- Exact symplectic weight of `rigidChainZVec`: all $2\beta_y\beta_x\alpha$ sites are distinct. -/
theorem pauliSymplecticWeight_rigidChainZVec {αx αy αz α βy βx : ℕ}
    [NeZero αx] [NeZero αy] [NeZero αz] [NeZero α]
    (hαy : βy * α = αy) (hαx : βx * α = αx) (g : ChamonSite αx αy αz) (hg : siteParity g = 0)
    (ν : ℤ) (hν : ν = 1 ∨ ν = -1) :
    pauliSymplecticWeight 0 (rigidChainZVec g ν α βy βx) = 2 * βy * βx * α := by
  have hX := pauliSymplecticWeight_rigidChainXVec (αx := αz) (αy := αy) (αz := αx)
    hαy hαx (swapXZ g) ((siteParity_swapXZ g).trans hg) ν hν
  rw [← hX, pauliSymplecticWeight_def, pauliSymplecticWeight_def]
  refine Finset.card_bij (fun d _ => swapXZData d)
    (fun d hd => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl <| by
      rw [← rigidChainZVec_eq_swapXZ]
      exact ((Finset.mem_filter.mp hd).2).resolve_left (by simp)⟩)
    (fun _ _ _ _ h => swapXZData.injective h)
    (fun d' hd' => ⟨swapXZData.symm d', Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr <| by
      rw [rigidChainZVec_eq_swapXZ, swapXZData.apply_symm_apply]
      exact ((Finset.mem_filter.mp hd').2).resolve_right (by simp)⟩,
      swapXZData.apply_symm_apply d'⟩)

private lemma rigidChainXVec_dotProduct_squareZVec_zero {αx αy αz : ℕ}
    [NeZero αx] [NeZero αy] [NeZero αz] (μ : ℤ) (hμ : μ = 1 ∨ μ = -1) :
    let α := chamonGcd αx αy αz
    rigidChainXVec (αx := αx) (αy := αy) (αz := αz) (0, 0, 0) μ α (αy / α) (αz / α) ⬝ᵥ
      squareZVec (αx := αx) (αy := αy) (αz := αz) (0, ⟨0, chamonGcd_pos αx αy αz⟩) =
      ((αy / α : ℕ) : ZMod 2) := by
  intro α
  have hα : NeZero α := ⟨Nat.ne_of_gt (chamonGcd_pos αx αy αz)⟩
  obtain ⟨hβx, hβy, hβz⟩ := div_chamonGcd_neZero (αx := αx) (αy := αy) (αz := αz)
  set βx := αx / α; set βy := αy / α; set βz := αz / α
  let Px (a : Fin βy × Fin βz × Fin (2 * α)) : ChamonSite αx αy αz :=
    (0, 0, 0) + (2 * a.1.val * α) • eyPlus + (2 * a.2.1.val * α) • ezPlus +
      a.2.2.val • (μ • ezPlus + eyMinus)
  let Pz (b : Fin βy × Fin βx × Fin α × Fin α) : ChamonSite αx αy αz :=
    baseGen αx αy αz 0 + (2 * 0) • eyPlus + (2 * b.1.val * α) • eyPlus +
      (2 * b.2.1.val * α) • exPlus + b.2.2.1.val • (repairedNu 0 • exPlus + eyPlus) +
      b.2.2.2.val • (repairedNu 0 • exPlus + eyMinus)
  have hpar : ∀ a, siteParity (Px a) = 0 := fun a => by
    simp only [Px, map_add, show siteParity ((0, 0, 0) : ChamonSite αx αy αz) = 0 from map_zero _,
      zero_add]
    rw [show 2 * a.1.val * α = 2 * (a.1.val * α) by ring,
      show 2 * a.2.1.val * α = 2 * (a.2.1.val * α) by ring, siteParity_two_nsmul,
      siteParity_two_nsmul, zero_add, zero_add, map_nsmul,
      (siteParity_even_shift (αx := αx) (αy := αy) (αz := αz) μ hμ).1, smul_zero]
  have hPx : rigidChainXVec (0, 0, 0) μ α βy βz = ∑ a, siteInd (Px a) := by
    funext d; simp only [rigidChainXVec_apply, Finset.sum_apply, Px]
    simp_rw [← Fintype.sum_prod_type']
  have hPz : squareZVec (αx := αx) (αy := αy) (αz := αz) (0, ⟨0, chamonGcd_pos αx αy αz⟩) =
      ∑ b, siteInd (Pz b) := by
    funext d; simp only [squareZVec_def, tiledSqZVec_apply, sqZSingleVec_apply, Finset.sum_apply,
      Pz, βx, βy, α]
    simp_rw [← Fintype.sum_prod_type']
  have hdot : ∀ a b, siteInd (Px a) ⬝ᵥ siteInd (Pz b) = if Px a = Pz b then (1 : ZMod 2) else 0 :=
    fun a b => by rw [siteInd_dotProduct _ (hpar a), siteInd_apply]
  rw [hPx, hPz, sum_dotProduct]
  simp_rw [dotProduct_sum, hdot]
  have hsol : ∀ a b, Px a = Pz b ↔ a.1 = b.1 ∧ a.2.1.val = 0 ∧ a.2.2.val = 0 ∧
      b.2.1.val = 0 ∧ b.2.2.1.val = 0 ∧ b.2.2.2.val = 0 := by
    rintro ⟨qy, qz, k⟩ ⟨qy', qx', l, l'⟩; constructor
    · intro heq
      have hx := congrArg Prod.fst heq; have hy := congrArg (fun p => p.2.1) heq
      have hz := congrArg (fun p => p.2.2) heq
      simp only [Px, Pz, baseGen_zero, repairedNu_zero, nsmul_site, zsmul_site, exPlus_def,
        eyPlus_def, eyMinus_def, ezPlus_def, Prod.fst_add, Prod.snd_add, mul_zero, mul_one,
        add_zero, zero_add] at hx hy hz
      obtain ⟨hqx0, hll'0⟩ := (zmod_mul_add_eq_zero_iff (div_chamonGcd_mul_x αx αy αz) qx'
        (l.val + l'.val) (by omega) (-1) (Or.inr rfl)).mp
        (by push_cast at hx ⊢; linear_combination -hx)
      obtain ⟨hqz0, hk0⟩ := (zmod_mul_add_eq_zero_iff (div_chamonGcd_mul_z αx αy αz) qz
        k.val k.isLt μ hμ).mp (by push_cast at hz ⊢; linear_combination hz)
      have hl0 : l.val = 0 := by omega
      have hl'0 : l'.val = 0 := by omega
      simp only [hk0, hl0, hl'0, Nat.cast_zero, zero_mul, add_zero, zero_add] at hy
      exact ⟨(zmod_two_mul_fin_eq_iff (div_chamonGcd_mul_y αx αy αz) qy qy').mp
        (by simpa [α] using hy), hqz0, hk0, hqx0, hl0, hl'0⟩
    · rintro ⟨rfl, hqz, hk, hqx, hl, hl'⟩
      dsimp only at hqz hk hqx hl hl'
      simp only [Px, Pz, baseGen_zero, hqz, hk, hqx, hl, hl', mul_zero, zero_mul, zero_nsmul,
        add_zero]
  have hαpos : 0 < α := chamonGcd_pos αx αy αz
  have hβx0 : 0 < βx := Nat.pos_of_ne_zero (NeZero.ne βx)
  have hβz0 : 0 < βz := Nat.pos_of_ne_zero (NeZero.ne βz)
  rw [Fintype.sum_prod_type]
  have hinner : ∀ qy : Fin βy, (∑ r : Fin βz × Fin (2 * α), ∑ b : Fin βy × Fin βx × Fin α × Fin α,
      if Px (qy, r) = Pz b then (1 : ZMod 2) else 0) = 1 := fun qy => by
    let r0 : Fin βz × Fin (2 * α) := (⟨0, hβz0⟩, ⟨0, by omega⟩)
    let b0 : Fin βy × Fin βx × Fin α × Fin α := (qy, ⟨0, hβx0⟩, ⟨0, hαpos⟩, ⟨0, hαpos⟩)
    rw [Finset.sum_eq_single r0]
    · rw [Finset.sum_eq_single b0]
      · simp [hsol, r0, b0]
      · intro b _ hne; rw [ite_eq_right_iff]; intro h
        obtain ⟨h1, _, _, h2, h3, h4⟩ := (hsol _ _).mp h
        exact (hne (by rcases b with ⟨b1, b2, b3, b4⟩; ext <;> simp_all [b0])).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro r _ hne; refine Finset.sum_eq_zero fun b _ => ?_
      rw [ite_eq_right_iff]; intro h
      obtain ⟨_, h1, h2, _, _, _⟩ := (hsol _ _).mp h
      exact (hne (by rcases r with ⟨r1, r2⟩; ext <;> simp_all [r0])).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hinner]; simp [βy]

private lemma squareXVec_zero_dotProduct_rigidChainZVec {αx αy αz : ℕ}
    [NeZero αx] [NeZero αy] [NeZero αz] (ν : ℤ) (hν : ν = 1 ∨ ν = -1) :
    let α := chamonGcd αx αy αz
    squareXVec (αx := αx) (αy := αy) (αz := αz) (0, ⟨0, chamonGcd_pos αx αy αz⟩) ⬝ᵥ
      rigidChainZVec (αx := αx) (αy := αy) (αz := αz) (0, 0, 0) ν α (αy / α) (αx / α) =
      ((αy / α : ℕ) : ZMod 2) := by
  intro α
  have hgcd : chamonGcd αz αy αx = α := by
    simp only [α, chamonGcd_def]
    calc Nat.gcd (Nat.gcd αz αy) αx = Nat.gcd αz (Nat.gcd αy αx) := Nat.gcd_assoc αz αy αx
      _ = Nat.gcd (Nat.gcd αx αy) αz := by rw [Nat.gcd_comm αy αx, Nat.gcd_comm]
  rw [dotProduct_comm, dotProduct, ← Equiv.sum_comp swapXZData.symm]
  have hrew : ∀ d' : ChamonData αz αy αx,
      rigidChainZVec (αx := αx) (αy := αy) (αz := αz) (0, 0, 0) ν α (αy / α) (αx / α)
        (swapXZData.symm d') *
      squareXVec (αx := αx) (αy := αy) (αz := αz) (0, ⟨0, chamonGcd_pos αx αy αz⟩)
        (swapXZData.symm d') =
      rigidChainXVec (αx := αz) (αy := αy) (αz := αx) (0, 0, 0) ν (chamonGcd αz αy αx)
        (αy / chamonGcd αz αy αx) (αx / chamonGcd αz αy αx) d' *
      squareZVec (αx := αz) (αy := αy) (αz := αx) (0, ⟨0, chamonGcd_pos αz αy αx⟩) d' :=
    fun d' => by
    congr 1
    · rw [rigidChainZVec_eq_swapXZ, swapXZData.apply_symm_apply, hgcd]; rfl
    · rw [squareXVec_def, squareZVec_def, tiledSqZVec_eq_swapXZ]
      simp only [baseGen_zero, repairedMu_zero, repairedNu_zero, mul_zero, zero_nsmul, add_zero,
        hgcd]; rfl
  simp_rw [hrew]
  change rigidChainXVec (αx := αz) (αy := αy) (αz := αx) (0, 0, 0) ν (chamonGcd αz αy αx)
      (αy / chamonGcd αz αy αx) (αx / chamonGcd αz αy αx) ⬝ᵥ
    squareZVec (αx := αz) (αy := αy) (αz := αx) (0, ⟨0, chamonGcd_pos αz αy αx⟩) =
    ((αy / α : ℕ) : ZMod 2)
  simpa only [hgcd] using
    rigidChainXVec_dotProduct_squareZVec_zero (αx := αz) (αy := αy) (αz := αx) ν hν

private lemma odd_natCast_zmod2 {n : ℕ} (h : Odd n) : (n : ZMod 2) = 1 := by
  obtain ⟨m, rfl⟩ := h
  push_cast
  have h2 : (2 : ZMod 2) = 0 := rfl
  simp [h2]

private lemma symplecticPairing_eq_zero_of_mem_stabSpace {αx αy αz : ℕ}
    [NeZero αx] [NeZero αy] [NeZero αz]
    {u : (ChamonData αx αy αz → ZMod 2) × (ChamonData αx αy αz → ZMod 2)}
    (hu : u ∈ chamonStabSpace αx αy αz) (a b : ChamonData αx αy αz → ZMod 2)
    (hcomm : ∀ s, symplecticPairing (stabXVec s) (stabZVec s) a b = 0) :
    symplecticPairing u.1 u.2 a b = 0 := by
  obtain ⟨R, rfl⟩ := mem_chamonStabSpace_iff.mp hu
  have hlin : ∀ (S : Finset (ChamonStabSite αx αy αz)),
      symplecticPairing (∑ s ∈ S, stabXVec s) (∑ s ∈ S, stabZVec s) a b =
        ∑ s ∈ S, symplecticPairing (stabXVec s) (stabZVec s) a b := fun S => by
    induction S using Finset.induction_on with
    | empty => simp [symplecticPairing_def]
    | @insert s S hs ih =>
      rw [Finset.sum_insert hs, Finset.sum_insert hs, Finset.sum_insert hs, ← ih]
      simp only [symplecticPairing_def, add_dotProduct]; ring
  rw [hlin]; exact Finset.sum_eq_zero fun s _ => hcomm s

/-- **Corollary 1 ($X$-chain)** (`Co_rigid`, `main.tex:407-416`): under `Odd (αy / α)`, the rigid
diagonal $X$-chain is a nontrivial logical operator of Pauli weight $2\beta_y\beta_z\alpha$. -/
theorem corollary1_rigidChainX {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (hodd : Odd (αy / chamonGcd αx αy αz)) (μ : ℤ) (hμ : μ = 1 ∨ μ = -1) :
    let α := chamonGcd αx αy αz
    let U := rigidChainXOp (αx := αx) (αy := αy) (αz := αz) (0, 0, 0) μ α (αy / α) (αz / α)
    U ∈ Subgroup.normalizer
      ((chamonStabilizer αx αy αz).subgroupOf (Matrix.pauliGroup (ChamonData αx αy αz)) :
        Set (Matrix.pauliGroup (ChamonData αx αy αz))) ∧
    U ∉ Subgroup.center (Matrix.pauliGroup (ChamonData αx αy αz)) ⊔
      (chamonStabilizer αx αy αz).subgroupOf (Matrix.pauliGroup (ChamonData αx αy αz)) ∧
    pauliWeight U = 2 * (αy / α) * (αz / α) * α := by
  intro α U
  have hα : NeZero α := ⟨Nat.ne_of_gt (chamonGcd_pos αx αy αz)⟩
  obtain ⟨hβx, hβy, hβz⟩ := div_chamonGcd_neZero (αx := αx) (αy := αy) (αz := αz)
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_normalizer_chamon_iff]; intro s
    simp only [U, rigidChainXOp_def, pauliXUnitary_def, pauliSymplecticRepr_pauliHermUnitary]
    rw [← tiledSqXVec_add_shift_eq_rigidChainXVec (div_chamonGcd_mul_y αx αy αz)]
    have hadd : ∀ u v : ChamonData αx αy αz → ZMod 2,
        symplecticPairing (stabXVec s) (stabZVec s) (u + v) 0 =
        symplecticPairing (stabXVec s) (stabZVec s) u 0 +
          symplecticPairing (stabXVec s) (stabZVec s) v 0 :=
      fun _ _ => by simp only [symplecticPairing_def, dotProduct_zero, dotProduct_add, zero_add]
    rw [hadd, symplecticPairing_stab_tiledSqX (div_chamonGcd_mul_y αx αy αz)
        (div_chamonGcd_mul_z αx αy αz) _ μ hμ s,
      symplecticPairing_stab_tiledSqX (div_chamonGcd_mul_y αx αy αz)
        (div_chamonGcd_mul_z αx αy αz) _ μ hμ s, add_zero]
  · intro hmem
    have hw := (mem_center_sup_chamon_iff U).mp hmem
    simp only [U, rigidChainXOp_def, pauliXUnitary_def, pauliSymplecticRepr_pauliHermUnitary] at hw
    have h0 := symplecticPairing_eq_zero_of_mem_stabSpace hw 0
      (squareZVec (αx := αx) (αy := αy) (αz := αz) (0, ⟨0, chamonGcd_pos αx αy αz⟩))
      (fun s => by
        rw [squareZVec_def]
        exact symplecticPairing_stab_tiledSqZ (div_chamonGcd_mul_y αx αy αz)
          (div_chamonGcd_mul_x αx αy αz) _ _ (repairedNu_pm_one 0) s)
    simp only [symplecticPairing_def, zero_dotProduct, add_zero] at h0
    rw [rigidChainXVec_dotProduct_squareZVec_zero μ hμ, odd_natCast_zmod2 hodd] at h0
    exact absurd h0 (by decide)
  · simp only [U, rigidChainXOp_def, pauliXUnitary_def, pauliWeight_pauliHermUnitary]
    exact pauliSymplecticWeight_rigidChainXVec (div_chamonGcd_mul_y αx αy αz)
      (div_chamonGcd_mul_z αx αy αz) (0, 0, 0) (map_zero _) μ hμ

/-- **Corollary 1 ($Z$-chain)** (`Co_rigid`, `main.tex:407-416`): under `Odd (αy / α)`, the rigid
diagonal $Z$-chain is a nontrivial logical operator of Pauli weight $2\beta_y\beta_x\alpha$. -/
theorem corollary1_rigidChainZ {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (hodd : Odd (αy / chamonGcd αx αy αz)) (ν : ℤ) (hν : ν = 1 ∨ ν = -1) :
    let α := chamonGcd αx αy αz
    let U := rigidChainZOp (αx := αx) (αy := αy) (αz := αz) (0, 0, 0) ν α (αy / α) (αx / α)
    U ∈ Subgroup.normalizer
      ((chamonStabilizer αx αy αz).subgroupOf (Matrix.pauliGroup (ChamonData αx αy αz)) :
        Set (Matrix.pauliGroup (ChamonData αx αy αz))) ∧
    U ∉ Subgroup.center (Matrix.pauliGroup (ChamonData αx αy αz)) ⊔
      (chamonStabilizer αx αy αz).subgroupOf (Matrix.pauliGroup (ChamonData αx αy αz)) ∧
    pauliWeight U = 2 * (αy / α) * (αx / α) * α := by
  intro α U
  have hα : NeZero α := ⟨Nat.ne_of_gt (chamonGcd_pos αx αy αz)⟩
  obtain ⟨hβx, hβy, hβz⟩ := div_chamonGcd_neZero (αx := αx) (αy := αy) (αz := αz)
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_normalizer_chamon_iff]; intro s
    simp only [U, rigidChainZOp_def, pauliZUnitary_def, pauliSymplecticRepr_pauliHermUnitary]
    rw [← tiledSqZVec_add_shift_eq_rigidChainZVec (div_chamonGcd_mul_y αx αy αz)]
    have hadd : ∀ u v : ChamonData αx αy αz → ZMod 2,
        symplecticPairing (stabXVec s) (stabZVec s) 0 (u + v) =
        symplecticPairing (stabXVec s) (stabZVec s) 0 u +
          symplecticPairing (stabXVec s) (stabZVec s) 0 v :=
      fun _ _ => by simp only [symplecticPairing_def, dotProduct_zero, dotProduct_add, add_zero]
    rw [hadd, symplecticPairing_stab_tiledSqZ (div_chamonGcd_mul_y αx αy αz)
        (div_chamonGcd_mul_x αx αy αz) _ ν hν s,
      symplecticPairing_stab_tiledSqZ (div_chamonGcd_mul_y αx αy αz)
        (div_chamonGcd_mul_x αx αy αz) _ ν hν s, add_zero]
  · intro hmem
    have hw := (mem_center_sup_chamon_iff U).mp hmem
    simp only [U, rigidChainZOp_def, pauliZUnitary_def, pauliSymplecticRepr_pauliHermUnitary] at hw
    have h0 := symplecticPairing_eq_zero_of_mem_stabSpace hw
      (squareXVec (αx := αx) (αy := αy) (αz := αz) (0, ⟨0, chamonGcd_pos αx αy αz⟩)) 0
      (fun s => by
        rw [squareXVec_def]
        exact symplecticPairing_stab_tiledSqX (div_chamonGcd_mul_y αx αy αz)
          (div_chamonGcd_mul_z αx αy αz) _ _ (repairedMu_pm_one 0) s)
    simp only [symplecticPairing_def, zero_dotProduct, zero_add] at h0
    rw [dotProduct_comm, squareXVec_zero_dotProduct_rigidChainZVec ν hν,
      odd_natCast_zmod2 hodd] at h0
    exact absurd h0 (by decide)
  · simp only [U, rigidChainZOp_def, pauliZUnitary_def, pauliWeight_pauliHermUnitary]
    exact pauliSymplecticWeight_rigidChainZVec (div_chamonGcd_mul_y αx αy αz)
      (div_chamonGcd_mul_x αx αy αz) (0, 0, 0) (map_zero _) ν hν

/-- Equal-dimension specialization of Corollary 1 ($X$-chain): weight $2\alpha$. -/
theorem corollary1_rigidChainX_equal (α : ℕ) [NeZero α] (μ : ℤ) (hμ : μ = 1 ∨ μ = -1) :
    let U := rigidChainXOp (αx := α) (αy := α) (αz := α) (0, 0, 0) μ α 1 1
    U ∈ Subgroup.normalizer
      ((chamonStabilizer α α α).subgroupOf (Matrix.pauliGroup (ChamonData α α α)) :
        Set (Matrix.pauliGroup (ChamonData α α α))) ∧
    U ∉ Subgroup.center (Matrix.pauliGroup (ChamonData α α α)) ⊔
      (chamonStabilizer α α α).subgroupOf (Matrix.pauliGroup (ChamonData α α α)) ∧
    pauliWeight U = 2 * α := by
  have hdiv : α / α = 1 := Nat.div_self (Nat.pos_of_ne_zero (NeZero.ne α))
  simpa [chamonGcd_self, hdiv] using
    corollary1_rigidChainX (αx := α) (αy := α) (αz := α)
      (by rw [chamonGcd_self, hdiv]; exact odd_one) μ hμ

/-- Equal-dimension specialization of Corollary 1 ($Z$-chain): weight $2\alpha$. -/
theorem corollary1_rigidChainZ_equal (α : ℕ) [NeZero α] (ν : ℤ) (hν : ν = 1 ∨ ν = -1) :
    let U := rigidChainZOp (αx := α) (αy := α) (αz := α) (0, 0, 0) ν α 1 1
    U ∈ Subgroup.normalizer
      ((chamonStabilizer α α α).subgroupOf (Matrix.pauliGroup (ChamonData α α α)) :
        Set (Matrix.pauliGroup (ChamonData α α α))) ∧
    U ∉ Subgroup.center (Matrix.pauliGroup (ChamonData α α α)) ⊔
      (chamonStabilizer α α α).subgroupOf (Matrix.pauliGroup (ChamonData α α α)) ∧
    pauliWeight U = 2 * α := by
  have hdiv : α / α = 1 := Nat.div_self (Nat.pos_of_ne_zero (NeZero.ne α))
  simpa [chamonGcd_self, hdiv] using
    corollary1_rigidChainZ (αx := α) (αy := α) (αz := α)
      (by rw [chamonGcd_self, hdiv]; exact odd_one) ν hν

/-! ### Section 3: Corollary 2 — Adjacent 4-Square Relations (`main.tex:425-445`) -/

/-- **Corollary 2 ($yz$-relation for $X$ tiled squares)**: exact identity on the nose. -/
theorem tiledSqX_adjacent4_yz {αx αy αz α βy βz : ℕ} [NeZero α] [NeZero βy] [NeZero βz]
    (hαy : βy * α = αy) (hαz : βz * α = αz) (μ : ℤ) (hμ : μ = 1 ∨ μ = -1)
    (s : ChamonStabSite αx αy αz) :
    tiledSqXVec (s.1 + ezPlus) μ α βy βz + tiledSqXVec (s.1 + ezMinus) μ α βy βz +
      tiledSqXVec (s.1 + eyPlus) μ α βy βz + tiledSqXVec (s.1 + eyMinus) μ α βy βz = 0 := by
  have hc1 := tiledSqXVec_add_shift_eq_rigidChainXVec hαy (s.1 + eyMinus) μ (βz := βz)
  have hc2 := tiledSqXVec_add_shift_eq_rigidChainXVec hαy (s.1 + (-μ) • ezPlus) μ (βz := βz)
  have hsh := rigidChainXVec_shift hαy hαz (s.1 + (-μ) • ezPlus) μ hμ
  rw [show (s.1 + eyMinus) + (μ • ezPlus + eyPlus) = s.1 + μ • ezPlus by
    ext <;> simp [eyPlus_def, eyMinus_def, ezPlus_def]] at hc1
  rw [show (s.1 + (-μ) • ezPlus) + (μ • ezPlus + eyPlus) = s.1 + eyPlus by
    ext <;> simp [eyPlus_def, ezPlus_def]] at hc2
  rw [show (s.1 + (-μ) • ezPlus) + (μ • ezPlus + eyMinus) = s.1 + eyMinus by
    ext <;> simp [eyMinus_def, ezPlus_def]] at hsh
  have hpm : tiledSqXVec (s.1 + ezPlus) μ α βy βz + tiledSqXVec (s.1 + ezMinus) μ α βy βz =
      tiledSqXVec (s.1 + μ • ezPlus) μ α βy βz + tiledSqXVec (s.1 + (-μ) • ezPlus) μ α βy βz := by
    have hneg : (-1 : ℤ) • (ezPlus : ChamonSite αx αy αz) = ezMinus := by
      ext <;> simp [ezPlus_def, ezMinus_def]
    rcases hμ with rfl | rfl
    · rw [one_zsmul, hneg]
    · rw [neg_neg, one_zsmul, hneg, add_comm]
  rw [hpm]; funext d
  have e1 := congrFun hc1 d; have e2 := congrFun hc2 d; have e3 := congrFun hsh d
  simp only [Pi.add_apply, Pi.zero_apply] at e1 e2 ⊢
  have hz2 : ∀ a b c d' e f : ZMod 2, a + b = e → c + d' = f → f = e → b + c + d' + a = 0 := by
    decide
  exact hz2 _ _ _ _ _ _ e1 e2 e3.symm

/-- **Corollary 2 ($xy$-relation for $X$ tiled squares)**: lies in `chamonStabSpace`. -/
theorem tiledSqX_adjacent4_xy_mem_stabSpace {αx αy αz α βy βz : ℕ}
    [NeZero αx] [NeZero αy] [NeZero αz] [NeZero α] [NeZero βy] [NeZero βz]
    (hαy : βy * α = αy) (hαz : βz * α = αz) (μ : ℤ) (hμ : μ = 1 ∨ μ = -1)
    (s : ChamonStabSite αx αy αz) :
    (tiledSqXVec (s.1 + exPlus) μ α βy βz + tiledSqXVec (s.1 + exMinus) μ α βy βz +
      tiledSqXVec (s.1 + eyPlus) μ α βy βz + tiledSqXVec (s.1 + eyMinus) μ α βy βz, 0) ∈
      chamonStabSpace αx αy αz := by
  let P (a : Fin βy × Fin βz × Fin α × Fin α) : ChamonSite αx αy αz :=
    s.1 + (2 * a.1.val * α) • eyPlus + (2 * a.2.1.val * α) • ezPlus +
      a.2.2.1.val • (μ • ezPlus + eyPlus) + a.2.2.2.val • (μ • ezPlus + eyMinus)
  have hpar : ∀ a, siteParity (P a) = 1 := fun a => by
    have he := siteParity_even_shift (αx := αx) (αy := αy) (αz := αz) μ hμ
    simp only [P, map_add, s.2]
    rw [show 2 * a.1.val * α = 2 * (a.1.val * α) by ring,
      show 2 * a.2.1.val * α = 2 * (a.2.1.val * α) by ring, siteParity_two_nsmul,
      siteParity_two_nsmul, map_nsmul, map_nsmul, he.1, he.2, smul_zero, smul_zero,
      add_zero, add_zero, add_zero, add_zero]
  let f : ChamonStabSite αx αy αz → ZMod 2 := fun t =>
    ∑ a : Fin βy × Fin βz × Fin α × Fin α, if t.1 = P a then (1 : ZMod 2) else 0
  have hstep : ∀ (e : ChamonSite αx αy αz) (d : ChamonData αx αy αz),
      (∑ t : ChamonStabSite αx αy αz, f t * siteInd (t.1 + e) d) =
        tiledSqXVec (s.1 + e) μ α βy βz d := fun e d => by
    simp only [f, Finset.sum_mul]; rw [Finset.sum_comm]
    have h1 : ∀ a, (∑ t : ChamonStabSite αx αy αz,
        (if t.1 = P a then (1 : ZMod 2) else 0) * siteInd (t.1 + e) d) = siteInd (P a + e) d :=
      fun a => by
        rw [Finset.sum_eq_single ⟨P a, hpar a⟩]
        · simp
        · intro t _ hne; simp [show t.1 ≠ P a from fun h => hne (Subtype.ext h)]
        · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [h1]; simp only [tiledSqXVec_apply, sqXSingleVec_apply]
    simp_rw [← Fintype.sum_prod_type']
    exact Finset.sum_congr rfl fun a _ => congrArg (fun p => siteInd p d) (by simp only [P]; abel)
  rw [chamonStabSpace_def]
  refine ⟨f, Prod.ext (funext fun d => ?_) (funext fun d => ?_)⟩
  · simp only [chamonStabMap_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, stabXVec_apply,
      mul_add, Finset.sum_add_distrib, Pi.add_apply, hstep]
  · simp only [chamonStabMap_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, stabZVec_apply,
      mul_add, Finset.sum_add_distrib, Pi.zero_apply, hstep]
    have hyz := congrFun (tiledSqX_adjacent4_yz hαy hαz μ hμ s) d
    simp only [Pi.add_apply, Pi.zero_apply] at hyz; linear_combination hyz

/-- **Corollary 2 ($zx$-relation for $X$ tiled squares)**: lies in `chamonStabSpace`. -/
theorem tiledSqX_adjacent4_zx_mem_stabSpace {αx αy αz α βy βz : ℕ}
    [NeZero αx] [NeZero αy] [NeZero αz] [NeZero α] [NeZero βy] [NeZero βz]
    (hαy : βy * α = αy) (hαz : βz * α = αz) (μ : ℤ) (hμ : μ = 1 ∨ μ = -1)
    (s : ChamonStabSite αx αy αz) :
    (tiledSqXVec (s.1 + ezPlus) μ α βy βz + tiledSqXVec (s.1 + ezMinus) μ α βy βz +
      tiledSqXVec (s.1 + exPlus) μ α βy βz + tiledSqXVec (s.1 + exMinus) μ α βy βz, 0) ∈
      chamonStabSpace αx αy αz := by
  have heq : tiledSqXVec (s.1 + ezPlus) μ α βy βz + tiledSqXVec (s.1 + ezMinus) μ α βy βz +
        tiledSqXVec (s.1 + exPlus) μ α βy βz + tiledSqXVec (s.1 + exMinus) μ α βy βz =
      tiledSqXVec (s.1 + exPlus) μ α βy βz + tiledSqXVec (s.1 + exMinus) μ α βy βz +
        tiledSqXVec (s.1 + eyPlus) μ α βy βz + tiledSqXVec (s.1 + eyMinus) μ α βy βz := by
    funext d; have hyz := congrFun (tiledSqX_adjacent4_yz hαy hαz μ hμ s) d
    simp only [Pi.add_apply, Pi.zero_apply] at hyz ⊢
    have hz2 : ∀ x1 x2 y1 y2 z1 z2 : ZMod 2,
        z1 + z2 + y1 + y2 = 0 → z1 + z2 + x1 + x2 = x1 + x2 + y1 + y2 := by decide
    exact hz2 _ _ _ _ _ _ hyz
  rw [heq]; exact tiledSqX_adjacent4_xy_mem_stabSpace hαy hαz μ hμ s

/-- **Corollary 2 (unitary `pauliGroup` form for $X$ tiled squares)** (`eq_4sqrare_ver_I`). -/
theorem tiledSqXOp_adjacent4 {αx αy αz α βy βz : ℕ}
    [NeZero αx] [NeZero αy] [NeZero αz] [NeZero α] [NeZero βy] [NeZero βz]
    (hαy : βy * α = αy) (hαz : βz * α = αz) (μ : ℤ) (hμ : μ = 1 ∨ μ = -1)
    (s : ChamonStabSite αx αy αz) :
    let Xop := fun g => pauliXUnitary (tiledSqXVec g μ α βy βz)
    let CS := Subgroup.center (Matrix.pauliGroup (ChamonData αx αy αz)) ⊔
      (chamonStabilizer αx αy αz).subgroupOf (Matrix.pauliGroup (ChamonData αx αy αz))
    Xop (s.1 + ezPlus) * Xop (s.1 + ezMinus) * Xop (s.1 + eyPlus) * Xop (s.1 + eyMinus) = 1 ∧
    Xop (s.1 + exPlus) * Xop (s.1 + exMinus) * Xop (s.1 + eyPlus) * Xop (s.1 + eyMinus) ∈ CS ∧
    Xop (s.1 + ezPlus) * Xop (s.1 + ezMinus) * Xop (s.1 + exPlus) * Xop (s.1 + exMinus) ∈ CS := by
  intro Xop CS
  refine ⟨by simp [Xop, tiledSqX_adjacent4_yz hαy hαz μ hμ s],
    by simp only [Xop, CS, pauliXUnitary_mul]
       rw [mem_center_sup_chamon_iff, pauliXUnitary_def, pauliSymplecticRepr_pauliHermUnitary]
       exact tiledSqX_adjacent4_xy_mem_stabSpace hαy hαz μ hμ s,
    by simp only [Xop, CS, pauliXUnitary_mul]
       rw [mem_center_sup_chamon_iff, pauliXUnitary_def, pauliSymplecticRepr_pauliHermUnitary]
       exact tiledSqX_adjacent4_zx_mem_stabSpace hαy hαz μ hμ s⟩

/-- **Corollary 2 (equal-dimension $X$ single-square form)**. -/
theorem sqXSingle_adjacent4_equal (α : ℕ) [NeZero α] (μ : ℤ) (hμ : μ = 1 ∨ μ = -1)
    (s : ChamonStabSite α α α) :
    let Xop := fun g => pauliXUnitary (sqXSingleVec g μ α)
    let CS := Subgroup.center (Matrix.pauliGroup (ChamonData α α α)) ⊔
      (chamonStabilizer α α α).subgroupOf (Matrix.pauliGroup (ChamonData α α α))
    Xop (s.1 + ezPlus) * Xop (s.1 + ezMinus) * Xop (s.1 + eyPlus) * Xop (s.1 + eyMinus) = 1 ∧
    Xop (s.1 + exPlus) * Xop (s.1 + exMinus) * Xop (s.1 + eyPlus) * Xop (s.1 + eyMinus) ∈ CS ∧
    Xop (s.1 + ezPlus) * Xop (s.1 + ezMinus) * Xop (s.1 + exPlus) * Xop (s.1 + exMinus) ∈ CS := by
  simpa [tiledSqXVec_one_one] using
    tiledSqXOp_adjacent4 (αx := α) (αy := α) (αz := α) (α := α) (βy := 1) (βz := 1)
      (one_mul α) (one_mul α) μ hμ s

/-- **Corollary 2 ($xy$-relation for $Z$ tiled squares)**: exact identity on the nose. -/
theorem tiledSqZ_adjacent4_xy {αx αy αz α βy βx : ℕ} [NeZero α] [NeZero βy] [NeZero βx]
    (hαy : βy * α = αy) (hαx : βx * α = αx) (ν : ℤ) (hν : ν = 1 ∨ ν = -1)
    (s : ChamonStabSite αx αy αz) :
    tiledSqZVec (s.1 + exPlus) ν α βy βx + tiledSqZVec (s.1 + exMinus) ν α βy βx +
      tiledSqZVec (s.1 + eyPlus) ν α βy βx + tiledSqZVec (s.1 + eyMinus) ν α βy βx = 0 := by
  funext d
  simp only [Pi.add_apply, Pi.zero_apply, tiledSqZVec_eq_swapXZ, map_add, swapXZ_steps.1,
    swapXZ_steps.2.1, swapXZ_steps.2.2.1, swapXZ_steps.2.2.2.1]
  exact congrFun (tiledSqX_adjacent4_yz hαy hαx ν hν (swapXZStab s)) (swapXZData d)

/-- **Corollary 2 ($yz$-relation for $Z$ tiled squares)**: lies in `chamonStabSpace`. -/
theorem tiledSqZ_adjacent4_yz_mem_stabSpace {αx αy αz α βy βx : ℕ}
    [NeZero αx] [NeZero αy] [NeZero αz] [NeZero α] [NeZero βy] [NeZero βx]
    (hαy : βy * α = αy) (hαx : βx * α = αx) (ν : ℤ) (hν : ν = 1 ∨ ν = -1)
    (s : ChamonStabSite αx αy αz) :
    (0, tiledSqZVec (s.1 + ezPlus) ν α βy βx + tiledSqZVec (s.1 + ezMinus) ν α βy βx +
      tiledSqZVec (s.1 + eyPlus) ν α βy βx + tiledSqZVec (s.1 + eyMinus) ν α βy βx) ∈
      chamonStabSpace αx αy αz := by
  have h := mem_chamonStabSpace_swapXZ (tiledSqX_adjacent4_xy_mem_stabSpace hαy hαx ν hν
    (swapXZStab s))
  convert h using 1; ext d
  · rfl
  · simp only [Pi.add_apply, tiledSqZVec_eq_swapXZ, map_add, swapXZ_steps.2.2.1,
      swapXZ_steps.2.2.2.1, swapXZ_steps.2.2.2.2.1, swapXZ_steps.2.2.2.2.2]; rfl

/-- **Corollary 2 ($zx$-relation for $Z$ tiled squares)**: lies in `chamonStabSpace`. -/
theorem tiledSqZ_adjacent4_zx_mem_stabSpace {αx αy αz α βy βx : ℕ}
    [NeZero αx] [NeZero αy] [NeZero αz] [NeZero α] [NeZero βy] [NeZero βx]
    (hαy : βy * α = αy) (hαx : βx * α = αx) (ν : ℤ) (hν : ν = 1 ∨ ν = -1)
    (s : ChamonStabSite αx αy αz) :
    (0, tiledSqZVec (s.1 + ezPlus) ν α βy βx + tiledSqZVec (s.1 + ezMinus) ν α βy βx +
      tiledSqZVec (s.1 + exPlus) ν α βy βx + tiledSqZVec (s.1 + exMinus) ν α βy βx) ∈
      chamonStabSpace αx αy αz := by
  have h := mem_chamonStabSpace_swapXZ (tiledSqX_adjacent4_zx_mem_stabSpace hαy hαx ν hν
    (swapXZStab s))
  convert h using 1; ext d
  · rfl
  · simp only [Pi.add_apply, tiledSqZVec_eq_swapXZ, map_add, swapXZ_steps.1, swapXZ_steps.2.1,
      swapXZ_steps.2.2.2.2.1, swapXZ_steps.2.2.2.2.2]
    change tiledSqXVec ((swapXZStab s).1 + exPlus) ν α βy βx (swapXZData d) +
        tiledSqXVec ((swapXZStab s).1 + exMinus) ν α βy βx (swapXZData d) +
        tiledSqXVec ((swapXZStab s).1 + ezPlus) ν α βy βx (swapXZData d) +
        tiledSqXVec ((swapXZStab s).1 + ezMinus) ν α βy βx (swapXZData d) = _
    ring

/-- **Corollary 2 (unitary `pauliGroup` form for $Z$ tiled squares)**. -/
theorem tiledSqZOp_adjacent4 {αx αy αz α βy βx : ℕ}
    [NeZero αx] [NeZero αy] [NeZero αz] [NeZero α] [NeZero βy] [NeZero βx]
    (hαy : βy * α = αy) (hαx : βx * α = αx) (ν : ℤ) (hν : ν = 1 ∨ ν = -1)
    (s : ChamonStabSite αx αy αz) :
    let Zop := fun g => pauliZUnitary (tiledSqZVec g ν α βy βx)
    let CS := Subgroup.center (Matrix.pauliGroup (ChamonData αx αy αz)) ⊔
      (chamonStabilizer αx αy αz).subgroupOf (Matrix.pauliGroup (ChamonData αx αy αz))
    Zop (s.1 + exPlus) * Zop (s.1 + exMinus) * Zop (s.1 + eyPlus) * Zop (s.1 + eyMinus) = 1 ∧
    Zop (s.1 + ezPlus) * Zop (s.1 + ezMinus) * Zop (s.1 + eyPlus) * Zop (s.1 + eyMinus) ∈ CS ∧
    Zop (s.1 + ezPlus) * Zop (s.1 + ezMinus) * Zop (s.1 + exPlus) * Zop (s.1 + exMinus) ∈ CS := by
  intro Zop CS
  refine ⟨by simp [Zop, tiledSqZ_adjacent4_xy hαy hαx ν hν s],
    by simp only [Zop, CS, pauliZUnitary_mul]
       rw [mem_center_sup_chamon_iff, pauliZUnitary_def, pauliSymplecticRepr_pauliHermUnitary]
       exact tiledSqZ_adjacent4_yz_mem_stabSpace hαy hαx ν hν s,
    by simp only [Zop, CS, pauliZUnitary_mul]
       rw [mem_center_sup_chamon_iff, pauliZUnitary_def, pauliSymplecticRepr_pauliHermUnitary]
       exact tiledSqZ_adjacent4_zx_mem_stabSpace hαy hαx ν hν s⟩

/-- **Corollary 2 (equal-dimension $Z$ single-square form)**. -/
theorem sqZSingle_adjacent4_equal (α : ℕ) [NeZero α] (ν : ℤ) (hν : ν = 1 ∨ ν = -1)
    (s : ChamonStabSite α α α) :
    let Zop := fun g => pauliZUnitary (sqZSingleVec g ν α)
    let CS := Subgroup.center (Matrix.pauliGroup (ChamonData α α α)) ⊔
      (chamonStabilizer α α α).subgroupOf (Matrix.pauliGroup (ChamonData α α α))
    Zop (s.1 + exPlus) * Zop (s.1 + exMinus) * Zop (s.1 + eyPlus) * Zop (s.1 + eyMinus) = 1 ∧
    Zop (s.1 + ezPlus) * Zop (s.1 + ezMinus) * Zop (s.1 + eyPlus) * Zop (s.1 + eyMinus) ∈ CS ∧
    Zop (s.1 + ezPlus) * Zop (s.1 + ezMinus) * Zop (s.1 + exPlus) * Zop (s.1 + exMinus) ∈ CS := by
  simpa [tiledSqZVec_one_one] using
    tiledSqZOp_adjacent4 (αx := α) (αy := α) (αz := α) (α := α) (βy := 1) (βx := 1)
      (one_mul α) (one_mul α) ν hν s

/-- **Counterexample to untiled `X_{sq}` in Corollary 2 (`main.tex:425-439`)**:
at `(2, 3, 5)` ($\alpha = 1$), the untiled 4-square product at $s = (1, 0, 0)$ anticommutes with
$S_{(1, 2, 0)}$, hence lies outside $N(\mathcal{S}_{\mathcal{D}})$ and
$Z(\mathcal{P}) \sqcup \mathcal{S}_{\mathcal{D}}$. -/
theorem corollary2_untiled_counterexample :
    let s : ChamonStabSite 2 3 5 := ⟨(1, 0, 0), by rw [siteParity_mk]; decide⟩
    let s' : ChamonStabSite 2 3 5 := ⟨(1, 2, 0), by rw [siteParity_mk]; decide⟩
    let v := sqXSingleVec (s.1 + ezPlus) 1 1 + sqXSingleVec (s.1 + ezMinus) 1 1 +
      sqXSingleVec (s.1 + eyPlus) 1 1 + sqXSingleVec (s.1 + eyMinus) 1 1
    chamonGcd 2 3 5 = 1 ∧
    symplecticPairing (stabXVec s') (stabZVec s') v 0 = 1 ∧
    pauliXUnitary v ∉ Subgroup.normalizer
      ((chamonStabilizer 2 3 5).subgroupOf (Matrix.pauliGroup (ChamonData 2 3 5)) :
        Set (Matrix.pauliGroup (ChamonData 2 3 5))) ∧
    pauliXUnitary v ∉ Subgroup.center (Matrix.pauliGroup (ChamonData 2 3 5)) ⊔
      (chamonStabilizer 2 3 5).subgroupOf (Matrix.pauliGroup (ChamonData 2 3 5)) := by
  intro s s' v
  have hsp : symplecticPairing (stabXVec s') (stabZVec s') v 0 = 1 := by
    rw [symplecticPairing_stab]
    simp only [v, Pi.zero_apply, Pi.add_apply, add_zero, zero_add, sqXSingleVec_apply,
      Fin.sum_univ_one, Fin.val_zero, zero_nsmul, siteInd_apply, s, s', eyPlus_def, eyMinus_def,
      ezPlus_def, ezMinus_def]; decide
  refine ⟨by rw [chamonGcd_def]; decide, hsp, fun hN => ?_, fun hCS => ?_⟩
  · have h0 := (mem_normalizer_chamon_iff (pauliXUnitary v)).mp hN s'
    simp only [pauliXUnitary_def, pauliSymplecticRepr_pauliHermUnitary] at h0
    rw [hsp] at h0; exact absurd h0 (by decide)
  · have hw := (mem_center_sup_chamon_iff (pauliXUnitary v)).mp hCS
    simp only [pauliXUnitary_def, pauliSymplecticRepr_pauliHermUnitary] at hw
    have h0 := symplecticPairing_eq_zero_of_mem_stabSpace hw (stabXVec s') (stabZVec s')
      (fun t => symplecticPairing_stab_stab t s')
    rw [symplecticPairing_comm, hsp] at h0; exact absurd h0 (by decide)

end

end Papers.arxiv_2303_05267
