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
import Mathlib.Data.Int.GCD
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.Finiteness

/-!
# Eigenspace Dimension and Symplectic Bridges (`Section 2.2`, `Section 3.1`)

Establishes the Bravyi eigenspace dimension formula $\dim \mathcal{E}_r = 2^{4\alpha}$
($\alpha = \gcd(\alpha_x, \alpha_y, \alpha_z)$, `main.tex:268–269`) and the symplectic centralizer
spanning bridge (`main.tex:310–318`) for the 3D Chamon stabilizer code under standard Lean axioms.

## Main declarations
- `mem_ker_chamonStabMap_iff`, `stabShiftOp`, `diffXYPlus`, `diffXYMinus`, `diffYZPlus`,
  `diffYZMinus`, `invSubspace`, `finrank_invSubspace_le`, `finrank_ker_chamonStabMap_le`
- `finrank_ker_chamonStabMap_swap_xy`, `finrank_ker_chamonStabMap_swap_yz`,
  `finrank_ker_chamonStabMap_swap_xz`
- `chamonSyndromeMap`, `logicalSpanMap`, `le_finrank_ker_chamonStabMap_of_canonicalPairs`,
  `finrank_ker_chamonStabMap_eq`, `finrank_chamonStabSpace_eq`, `natCard_chamonStabilizer_eq`,
  `finrank_stabilizerCodespace_chamon`, `chamonCodespaceEquivEigenspace`,
  `finrank_chamonEigenspace_eq`, `chamonStabSpace_sup_logicalSpan_eq_ker`,
  `mem_chamonStabSpace_of_symplecticPairing_eq_zero`
-/

namespace Papers.arxiv_2303_05267

open _root_.Matrix QuantumCode

public section

/-! ### Section 1: Kernel equations and commuting difference operators -/

/-- Adding an odd-parity unit step to a data qubit site yields a stabilizer site. -/
theorem parity_data_add_step {αx αy αz : ℕ} (d : ChamonData αx αy αz)
    (e : ChamonSite αx αy αz) (he : siteParity e = 1) : siteParity (d.1 + e) = 1 := by
  rw [map_add, d.2, he, zero_add]

private lemma apply_subtype_eq {α β : Type*} {p : α → Prop} (f : Subtype p → β)
    {x y : α} {hx : p x} {hy : p y} (h : x = y) : f ⟨x, hx⟩ = f ⟨y, hy⟩ := by subst h; rfl

private lemma exPlus_add_exMinus {αx αy αz : ℕ} :
    (exPlus : ChamonSite αx αy αz) + exMinus = 0 := by ext <;> simp [exPlus_def, exMinus_def]
private lemma eyPlus_add_eyMinus {αx αy αz : ℕ} :
    (eyPlus : ChamonSite αx αy αz) + eyMinus = 0 := by ext <;> simp [eyPlus_def, eyMinus_def]
private lemma ezPlus_add_ezMinus {αx αy αz : ℕ} :
    (ezPlus : ChamonSite αx αy αz) + ezMinus = 0 := by ext <;> simp [ezPlus_def, ezMinus_def]
private lemma zmod2_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b := by revert a b; decide

private lemma sum_mul_siteInd {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (f : ChamonStabSite αx αy αz → ZMod 2) (d : ChamonData αx αy αz)
    (e e' : ChamonSite αx αy αz) (he' : siteParity e' = 1) (hneg : e + e' = 0) :
    ∑ s : ChamonStabSite αx αy αz, f s * siteInd (s.1 + e) d =
      f ⟨d.1 + e', parity_data_add_step d e' he'⟩ := by
  rw [Finset.sum_eq_single ⟨d.1 + e', parity_data_add_step d e' he'⟩]
  · have hEq : d.1 = d.1 + e' + e := by
      calc d.1 = d.1 + (e + e') := by rw [hneg, add_zero]
        _ = d.1 + e' + e := by abel
    simp [siteInd_apply, ← hEq]
  · intro s _ hne
    have hneq : d.1 ≠ s.1 + e := fun h => hne <| Subtype.ext <| by
      calc s.1 = s.1 + (e + e') := by rw [hneg, add_zero]
        _ = (s.1 + e) + e' := by abel
        _ = d.1 + e' := by rw [← h]
    simp [siteInd_apply, hneq]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma sum_four_siteInd {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (f : ChamonStabSite αx αy αz → ZMod 2) (d : ChamonData αx αy αz)
    (e₁ e₁' e₂ e₂' : ChamonSite αx αy αz)
    (h1 : siteParity e₁ = 1) (h1' : siteParity e₁' = 1)
    (h2 : siteParity e₂ = 1) (h2' : siteParity e₂' = 1)
    (he1 : e₁ + e₁' = 0) (he2 : e₂ + e₂' = 0) :
    ∑ s : ChamonStabSite αx αy αz, f s * (siteInd (s.1 + e₁) d + siteInd (s.1 + e₁') d +
        siteInd (s.1 + e₂) d + siteInd (s.1 + e₂') d) =
      f ⟨d.1 + e₁, parity_data_add_step d e₁ h1⟩ + f ⟨d.1 + e₁', parity_data_add_step d e₁' h1'⟩ +
      f ⟨d.1 + e₂, parity_data_add_step d e₂ h2⟩ +
        f ⟨d.1 + e₂', parity_data_add_step d e₂' h2'⟩ := by
  simp only [mul_add, Finset.sum_add_distrib]
  rw [sum_mul_siteInd f d e₁ e₁' h1' he1,
    sum_mul_siteInd f d e₁' e₁ h1 (by rw [add_comm, he1]),
    sum_mul_siteInd f d e₂ e₂' h2' he2,
    sum_mul_siteInd f d e₂' e₂ h2 (by rw [add_comm, he2])]; ring

/-- Explicit local recurrence characterization of `LinearMap.ker (chamonStabMap αx αy αz)`:
a selector $f : \mathcal{A} \setminus \mathcal{D} \to \mathbb{F}_2$ lies in the kernel iff at
every data qubit $d \in \mathcal{D}$ the $X$- and $Z$-neighbor sums both vanish. -/
theorem mem_ker_chamonStabMap_iff {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    {f : ChamonStabSite αx αy αz → ZMod 2} :
    f ∈ LinearMap.ker (chamonStabMap αx αy αz) ↔
      ∀ d : ChamonData αx αy αz,
        (f ⟨d.1 + exPlus, parity_data_add_step d exPlus siteParity_exPlus⟩ +
         f ⟨d.1 + exMinus, parity_data_add_step d exMinus siteParity_exMinus⟩ +
         f ⟨d.1 + eyPlus, parity_data_add_step d eyPlus siteParity_eyPlus⟩ +
         f ⟨d.1 + eyMinus, parity_data_add_step d eyMinus siteParity_eyMinus⟩ = 0) ∧
        (f ⟨d.1 + eyPlus, parity_data_add_step d eyPlus siteParity_eyPlus⟩ +
         f ⟨d.1 + eyMinus, parity_data_add_step d eyMinus siteParity_eyMinus⟩ +
         f ⟨d.1 + ezPlus, parity_data_add_step d ezPlus siteParity_ezPlus⟩ +
         f ⟨d.1 + ezMinus, parity_data_add_step d ezMinus siteParity_ezMinus⟩ = 0) := by
  have hX : ∀ d, (∑ s : ChamonStabSite αx αy αz, f s • stabXVec s) d = _ := fun d => by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, stabXVec_apply]
    exact sum_four_siteInd f d exPlus exMinus eyPlus eyMinus siteParity_exPlus siteParity_exMinus
      siteParity_eyPlus siteParity_eyMinus exPlus_add_exMinus eyPlus_add_eyMinus
  have hZ : ∀ d, (∑ s : ChamonStabSite αx αy αz, f s • stabZVec s) d = _ := fun d => by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, stabZVec_apply]
    exact sum_four_siteInd f d eyPlus eyMinus ezPlus ezMinus siteParity_eyPlus siteParity_eyMinus
      siteParity_ezPlus siteParity_ezMinus eyPlus_add_eyMinus ezPlus_add_ezMinus
  rw [LinearMap.mem_ker, chamonStabMap_apply, Prod.mk_eq_zero]
  exact ⟨fun ⟨h1, h2⟩ d => ⟨by rw [← hX d, h1]; rfl, by rw [← hZ d, h2]; rfl⟩,
    fun h => ⟨funext fun d => by rw [hX d]; exact (h d).1,
              funext fun d => by rw [hZ d]; exact (h d).2⟩⟩

/-- Translation operator on stabilizer-site functions induced by an even-parity lattice vector. -/
def stabShiftOp {αx αy αz : ℕ} (v : ChamonSite αx αy αz) (hv : siteParity v = 0) :
    (ChamonStabSite αx αy αz → ZMod 2) →ₗ[ZMod 2] (ChamonStabSite αx αy αz → ZMod 2) where
  toFun f s := f ⟨s.1 + v, by rw [map_add, s.2, hv, add_zero]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem stabShiftOp_apply {αx αy αz : ℕ} (v : ChamonSite αx αy αz)
    (hv : siteParity v = 0) (f : ChamonStabSite αx αy αz → ZMod 2)
    (s : ChamonStabSite αx αy αz) :
    stabShiftOp v hv f s = f ⟨s.1 + v, by rw [map_add, s.2, hv, add_zero]⟩ := by rfl

theorem stabShiftOp_comm {αx αy αz : ℕ} (v₁ v₂ : ChamonSite αx αy αz)
    (hv₁ : siteParity v₁ = 0) (hv₂ : siteParity v₂ = 0) (f : ChamonStabSite αx αy αz → ZMod 2) :
    stabShiftOp v₁ hv₁ (stabShiftOp v₂ hv₂ f) = stabShiftOp v₂ hv₂ (stabShiftOp v₁ hv₁ f) :=
  funext fun s => apply_subtype_eq f (add_right_comm s.1 v₁ v₂)

private lemma parity_add_odd {αx αy αz : ℕ} {e₁ e₂ : ChamonSite αx αy αz}
    (h₁ : siteParity e₁ = 1) (h₂ : siteParity e₂ = 1) : siteParity (e₁ + e₂) = 0 := by
  rw [map_add, h₁, h₂]; decide

/-- Forward $xy$-difference operator $D_1 = T_{e_x^+ + e_y^+} + I$. -/
def diffXYPlus (αx αy αz : ℕ) :
    (ChamonStabSite αx αy αz → ZMod 2) →ₗ[ZMod 2] (ChamonStabSite αx αy αz → ZMod 2) :=
  stabShiftOp (exPlus + eyPlus) (parity_add_odd siteParity_exPlus siteParity_eyPlus) + LinearMap.id

/-- Backward $xy$-difference operator $D_2 = T_{e_x^+ + e_y^-} + I$. -/
def diffXYMinus (αx αy αz : ℕ) :
    (ChamonStabSite αx αy αz → ZMod 2) →ₗ[ZMod 2] (ChamonStabSite αx αy αz → ZMod 2) :=
  stabShiftOp (exPlus + eyMinus) (parity_add_odd siteParity_exPlus siteParity_eyMinus) +
    LinearMap.id

/-- Forward $yz$-difference operator $E_1 = T_{e_y^+ + e_z^+} + I$. -/
def diffYZPlus (αx αy αz : ℕ) :
    (ChamonStabSite αx αy αz → ZMod 2) →ₗ[ZMod 2] (ChamonStabSite αx αy αz → ZMod 2) :=
  stabShiftOp (eyPlus + ezPlus) (parity_add_odd siteParity_eyPlus siteParity_ezPlus) + LinearMap.id

/-- Backward $yz$-difference operator $E_2 = T_{e_y^+ + e_z^-} + I$. -/
def diffYZMinus (αx αy αz : ℕ) :
    (ChamonStabSite αx αy αz → ZMod 2) →ₗ[ZMod 2] (ChamonStabSite αx αy αz → ZMod 2) :=
  stabShiftOp (eyPlus + ezMinus) (parity_add_odd siteParity_eyPlus siteParity_ezMinus) +
    LinearMap.id

@[simp] theorem diffXYPlus_apply {αx αy αz : ℕ} (f : ChamonStabSite αx αy αz → ZMod 2)
    (s : ChamonStabSite αx αy αz) : diffXYPlus αx αy αz f s = f ⟨s.1 + (exPlus + eyPlus), by
      rw [map_add, s.2, parity_add_odd siteParity_exPlus siteParity_eyPlus, add_zero]⟩ + f s :=
  by rfl

@[simp] theorem diffXYMinus_apply {αx αy αz : ℕ} (f : ChamonStabSite αx αy αz → ZMod 2)
    (s : ChamonStabSite αx αy αz) : diffXYMinus αx αy αz f s = f ⟨s.1 + (exPlus + eyMinus), by
      rw [map_add, s.2, parity_add_odd siteParity_exPlus siteParity_eyMinus, add_zero]⟩ + f s :=
  by rfl

@[simp] theorem diffYZPlus_apply {αx αy αz : ℕ} (f : ChamonStabSite αx αy αz → ZMod 2)
    (s : ChamonStabSite αx αy αz) : diffYZPlus αx αy αz f s = f ⟨s.1 + (eyPlus + ezPlus), by
      rw [map_add, s.2, parity_add_odd siteParity_eyPlus siteParity_ezPlus, add_zero]⟩ + f s :=
  by rfl

@[simp] theorem diffYZMinus_apply {αx αy αz : ℕ} (f : ChamonStabSite αx αy αz → ZMod 2)
    (s : ChamonStabSite αx αy αz) : diffYZMinus αx αy αz f s = f ⟨s.1 + (eyPlus + ezMinus), by
      rw [map_add, s.2, parity_add_odd siteParity_eyPlus siteParity_ezMinus, add_zero]⟩ + f s :=
  by rfl

private lemma addId_comm {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (T₁ T₂ : V →ₗ[ZMod 2] V) (h : ∀ g, T₁ (T₂ g) = T₂ (T₁ g)) (f : V) :
    (T₁ + (LinearMap.id : V →ₗ[ZMod 2] V)) ((T₂ + (LinearMap.id : V →ₗ[ZMod 2] V)) f) =
      (T₂ + (LinearMap.id : V →ₗ[ZMod 2] V)) ((T₁ + (LinearMap.id : V →ₗ[ZMod 2] V)) f) := by
  simp only [LinearMap.add_apply, LinearMap.id_apply, map_add, h]; abel

theorem diffXYPlus_diffYZPlus_comm {αx αy αz : ℕ} (f : ChamonStabSite αx αy αz → ZMod 2) :
    diffXYPlus αx αy αz (diffYZPlus αx αy αz f) = diffYZPlus αx αy αz (diffXYPlus αx αy αz f) :=
  addId_comm _ _ (stabShiftOp_comm _ _ _ _) f

theorem diffXYMinus_diffYZPlus_comm {αx αy αz : ℕ} (f : ChamonStabSite αx αy αz → ZMod 2) :
    diffXYMinus αx αy αz (diffYZPlus αx αy αz f) =
      diffYZPlus αx αy αz (diffXYMinus αx αy αz f) := addId_comm _ _ (stabShiftOp_comm _ _ _ _) f

theorem diffXYPlus_diffYZMinus_comm {αx αy αz : ℕ} (f : ChamonStabSite αx αy αz → ZMod 2) :
    diffXYPlus αx αy αz (diffYZMinus αx αy αz f) =
      diffYZMinus αx αy αz (diffXYPlus αx αy αz f) := addId_comm _ _ (stabShiftOp_comm _ _ _ _) f

private lemma diff_comp_eq_zero {αx αy αz : ℕ}
    (f : ChamonStabSite αx αy αz → ZMod 2) (e₁ e₁' e₂ e₂' : ChamonSite αx αy αz)
    (h1 : siteParity e₁ = 1) (h1' : siteParity e₁' = 1)
    (h2 : siteParity e₂ = 1) (h2' : siteParity e₂' = 1)
    (he1 : e₁ + e₁' = 0) (he2 : e₂ + e₂' = 0) (s : ChamonStabSite αx αy αz)
    (hd : let d : ChamonData αx αy αz := ⟨s.1 + e₁, parity_add_step s e₁ h1⟩
      f ⟨d.1 + e₁, parity_data_add_step d e₁ h1⟩ + f ⟨d.1 + e₁', parity_data_add_step d e₁' h1'⟩ +
      f ⟨d.1 + e₂, parity_data_add_step d e₂ h2⟩ + f ⟨d.1 + e₂', parity_data_add_step d e₂' h2'⟩ =
        0) :
    ((stabShiftOp (e₁ + e₂') (parity_add_odd h1 h2') + LinearMap.id :
      (ChamonStabSite αx αy αz → ZMod 2) →ₗ[ZMod 2] (ChamonStabSite αx αy αz → ZMod 2))
      ((stabShiftOp (e₁ + e₂) (parity_add_odd h1 h2) + LinearMap.id :
        (ChamonStabSite αx αy αz → ZMod 2) →ₗ[ZMod 2] (ChamonStabSite αx αy αz → ZMod 2)) f)) s =
      0 := by
  let d : ChamonData αx αy αz := ⟨s.1 + e₁, parity_add_step s e₁ h1⟩
  simp only [LinearMap.add_apply, LinearMap.id_apply, Pi.add_apply, stabShiftOp_apply]
  have t1 : ∀ h, f ⟨s.1 + (e₁ + e₂') + (e₁ + e₂), h⟩ =
      f ⟨d.1 + e₁, parity_data_add_step d e₁ h1⟩ := fun _ => apply_subtype_eq f (by
    calc s.1 + (e₁ + e₂') + (e₁ + e₂) = s.1 + e₁ + e₁ + (e₂ + e₂') := by abel
      _ = d.1 + e₁ := by rw [he2, add_zero])
  have t2 : f s = f ⟨d.1 + e₁', parity_data_add_step d e₁' h1'⟩ := apply_subtype_eq f (by
    calc s.1 = s.1 + (e₁ + e₁') := by rw [he1, add_zero]
      _ = d.1 + e₁' := (add_assoc s.1 e₁ e₁').symm)
  rw [t1, t2, apply_subtype_eq f (hy := parity_data_add_step d e₂ h2) (add_assoc s.1 e₁ e₂).symm,
    apply_subtype_eq f (hy := parity_data_add_step d e₂' h2') (add_assoc s.1 e₁ e₂').symm]
  calc _ = f ⟨d.1 + e₁, _⟩ + f ⟨d.1 + e₁', _⟩ + f ⟨d.1 + e₂, _⟩ + f ⟨d.1 + e₂', _⟩ := by ring
    _ = 0 := hd

theorem diffXYMinus_diffXYPlus_eq_zero_of_mem_ker {αx αy αz : ℕ}
    [NeZero αx] [NeZero αy] [NeZero αz] {f : ChamonStabSite αx αy αz → ZMod 2}
    (hf : f ∈ LinearMap.ker (chamonStabMap αx αy αz)) :
    diffXYMinus αx αy αz (diffXYPlus αx αy αz f) = 0 :=
  funext fun s => diff_comp_eq_zero f exPlus exMinus eyPlus eyMinus
    siteParity_exPlus siteParity_exMinus siteParity_eyPlus siteParity_eyMinus
    exPlus_add_exMinus eyPlus_add_eyMinus s (mem_ker_chamonStabMap_iff.mp hf _).1

theorem diffYZMinus_diffYZPlus_eq_zero_of_mem_ker {αx αy αz : ℕ}
    [NeZero αx] [NeZero αy] [NeZero αz] {f : ChamonStabSite αx αy αz → ZMod 2}
    (hf : f ∈ LinearMap.ker (chamonStabMap αx αy αz)) :
    diffYZMinus αx αy αz (diffYZPlus αx αy αz f) = 0 :=
  funext fun s => diff_comp_eq_zero f eyPlus eyMinus ezPlus ezMinus
    siteParity_eyPlus siteParity_eyMinus siteParity_ezPlus siteParity_ezMinus
    eyPlus_add_eyMinus ezPlus_add_ezMinus s (mem_ker_chamonStabMap_iff.mp hf _).2

/-! ### Section 2: Invariant subspace bound (`finrank ≤ gcd(gcd αx αy, αz)`) -/

/-- Sign-indexed invariant subspace of functions annihilated by one $xy$-difference and one
$yz$-difference operator (`true` selects $+$, `false` selects $-$). -/
def invSubspace (αx αy αz : ℕ) (σ₁ σ₂ : Bool) :
    Submodule (ZMod 2) (ChamonStabSite αx αy αz → ZMod 2) :=
  LinearMap.ker (if σ₁ then diffXYPlus αx αy αz else diffXYMinus αx αy αz) ⊓
    LinearMap.ker (if σ₂ then diffYZPlus αx αy αz else diffYZMinus αx αy αz)

theorem invSubspace_def (αx αy αz : ℕ) (σ₁ σ₂ : Bool) :
    invSubspace αx αy αz σ₁ σ₂ =
      LinearMap.ker (if σ₁ then diffXYPlus αx αy αz else diffXYMinus αx αy αz) ⊓
        LinearMap.ker (if σ₂ then diffYZPlus αx αy αz else diffYZMinus αx αy αz) := by rfl

private lemma shift_inv_of_eq {αx αy αz : ℕ} {h : ChamonStabSite αx αy αz → ZMod 2}
    {v w : ChamonSite αx αy αz} (hv : siteParity v = 0) (hw : siteParity w = 0) (heq : v = w)
    (hw_inv : ∀ s, h ⟨s.1 + w, by rw [map_add, s.2, hw, add_zero]⟩ = h s) (s) :
    h ⟨s.1 + v, by rw [map_add, s.2, hv, add_zero]⟩ = h s :=
  (apply_subtype_eq h (congrArg (s.1 + ·) heq)).trans (hw_inv s)

private lemma shift_inv_zsmul {αx αy αz : ℕ} {h : ChamonStabSite αx αy αz → ZMod 2}
    {v : ChamonSite αx αy αz} (hv : siteParity v = 0)
    (hh : ∀ s, h ⟨s.1 + v, by rw [map_add, s.2, hv, add_zero]⟩ = h s) (k : ℤ) (s) :
    h ⟨s.1 + k • v, by rw [map_add, map_zsmul, s.2, hv, smul_zero, add_zero]⟩ = h s := by
  have hneg : ∀ t : ChamonStabSite αx αy αz,
      h ⟨t.1 - v, by rw [map_sub, t.2, hv, sub_zero]⟩ = h t := fun t =>
    ((apply_subtype_eq h (sub_add_cancel t.1 v)).symm.trans
      (hh ⟨t.1 - v, by rw [map_sub, t.2, hv, sub_zero]⟩)).symm
  induction k using Int.induction_on generalizing s with
  | zero => exact apply_subtype_eq h (by simp)
  | succ n ih =>
    exact (apply_subtype_eq h (show s.1 + ((n : ℤ) + 1) • v = (s.1 + (n : ℤ) • v) + v by
      rw [add_smul, one_smul, add_assoc])).trans
      ((hh ⟨s.1 + (n : ℤ) • v, by rw [map_add, map_zsmul, s.2, hv, smul_zero, add_zero]⟩).trans
        (ih s))
  | pred n ih =>
    exact (apply_subtype_eq h (show s.1 + (-(n : ℤ) - 1) • v = (s.1 + (-(n : ℤ)) • v) - v by
      rw [sub_smul, one_smul, add_sub_assoc])).trans
      ((hneg ⟨s.1 + (-(n : ℤ)) • v, by rw [map_add, map_zsmul, s.2, hv, smul_zero, add_zero]⟩).trans
        (ih s))

private lemma shift_inv_add {αx αy αz : ℕ} {h : ChamonStabSite αx αy αz → ZMod 2}
    {v₁ v₂ : ChamonSite αx αy αz} (hv₁ : siteParity v₁ = 0) (hv₂ : siteParity v₂ = 0)
    (h₁ : ∀ s, h ⟨s.1 + v₁, by rw [map_add, s.2, hv₁, add_zero]⟩ = h s)
    (h₂ : ∀ s, h ⟨s.1 + v₂, by rw [map_add, s.2, hv₂, add_zero]⟩ = h s) (s) :
    h ⟨s.1 + (v₁ + v₂), by rw [map_add, map_add, s.2, hv₁, hv₂, add_zero, add_zero]⟩ = h s :=
  (apply_subtype_eq h (add_assoc s.1 v₁ v₂).symm).trans
    ((h₂ ⟨s.1 + v₁, by rw [map_add, s.2, hv₁, add_zero]⟩).trans (h₁ s))

private lemma parity_zsmul {αx αy αz : ℕ} {v : ChamonSite αx αy αz}
    (hv : siteParity v = 0) (k : ℤ) : siteParity (k • v) = 0 := by rw [map_zsmul, hv, smul_zero]

private lemma parity_add_zsmul {αx αy αz : ℕ} (s : ChamonStabSite αx αy αz)
    {v : ChamonSite αx αy αz} (hv : siteParity v = 0) (k : ℤ) :
    siteParity (s.1 + k • v) = 1 := by rw [map_add, s.2, parity_zsmul hv k, add_zero]

private lemma shift_inv_gcd {αx αy αz : ℕ} {h : ChamonStabSite αx αy αz → ZMod 2}
    {v : ChamonSite αx αy αz} (hv : siteParity v = 0) {a b : ℕ}
    (ha : ∀ s, h ⟨s.1 + (a : ℤ) • v, parity_add_zsmul s hv a⟩ = h s)
    (hb : ∀ s, h ⟨s.1 + (b : ℤ) • v, parity_add_zsmul s hv b⟩ = h s) (s) :
    h ⟨s.1 + ((Nat.gcd a b : ℕ) : ℤ) • v, parity_add_zsmul s hv _⟩ = h s := by
  have hEq : ((Nat.gcd a b : ℕ) : ℤ) • v =
      (Nat.gcdA a b) • ((a : ℤ) • v) + (Nat.gcdB a b) • ((b : ℤ) • v) := by
    rw [Nat.gcd_eq_gcd_ab a b, add_smul, mul_comm (a : ℤ), mul_comm (b : ℤ), mul_smul, mul_smul]
  have h1 := parity_zsmul (parity_zsmul hv a) (Nat.gcdA a b)
  have h2 := parity_zsmul (parity_zsmul hv b) (Nat.gcdB a b)
  exact shift_inv_of_eq (parity_zsmul hv _) (by rw [map_add, h1, h2, add_zero]) hEq
    (shift_inv_add h1 h2 (shift_inv_zsmul (parity_zsmul hv a) ha _)
      (shift_inv_zsmul (parity_zsmul hv b) hb _)) s

private lemma zsmul_two_self (n : ℕ) : (n : ℤ) • (2 : ZMod (2 * n)) = 0 := by
  rw [zsmul_eq_mul, Int.cast_natCast,
    show (2 : ZMod (2 * n)) = ((2 : ℕ) : ZMod (2 * n)) from rfl,
    ← Nat.cast_mul, mul_comm, ZMod.natCast_self]

private lemma zsmul_two_mul_self (n : ℕ) (c : ZMod (2 * n)) : (2 * n : ℤ) • c = 0 := by
  rw [zsmul_eq_mul, show (2 * n : ℤ) = ((2 * n : ℕ) : ℤ) by push_cast; ring,
    Int.cast_natCast, ZMod.natCast_self, zero_mul]

private lemma odd_x_siteParity {αx αy αz : ℕ} (k : ℕ) :
    siteParity ((((2 * k + 1 : ℕ) : ZMod (2 * αx)), (0 : ZMod (2 * αy)),
      (0 : ZMod (2 * αz))) : ChamonSite αx αy αz) = 1 := by
  rw [siteParity_mk]; simp only [map_zero, add_zero, map_natCast]
  push_cast; have h2 : (2 : ZMod 2) = 0 := rfl; rw [h2, zero_mul, zero_add]

private lemma cancel_sign_coord {n : ℕ} [NeZero n] (s : ℤ) (hs : s * s = 1) (x : ZMod (2 * n)) :
    x + (-s * (x.val : ℤ)) • (s : ZMod (2 * n)) = 0 := by
  rw [zsmul_eq_mul, ← Int.cast_mul, show (-s * (x.val : ℤ)) * s = -((s * s) * (x.val : ℤ)) by ring,
    hs, one_mul, Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val, add_neg_cancel]

/-- Bézout upper bound: each sign-indexed invariant subspace has $\mathbb{F}_2$-dimension at most
$\alpha = \gcd(\gcd(\alpha_x, \alpha_y), \alpha_z)$. -/
theorem finrank_invSubspace_le (αx αy αz : ℕ) [NeZero αx] [NeZero αy] [NeZero αz]
    (σ₁ σ₂ : Bool) :
    Module.finrank (ZMod 2) (invSubspace αx αy αz σ₁ σ₂) ≤ Nat.gcd (Nat.gcd αx αy) αz := by
  set g₁₂ : ℕ := Nat.gcd αx αy; set g : ℕ := Nat.gcd g₁₂ αz
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right g₁₂ (Nat.pos_of_ne_zero (NeZero.ne αz))
  let eval : invSubspace αx αy αz σ₁ σ₂ →ₗ[ZMod 2] (Fin g → ZMod 2) :=
    { toFun := fun h k =>
        h.1 ⟨(((2 * k.val + 1 : ℕ) : ZMod (2 * αx)), 0, 0), odd_x_siteParity k.val⟩
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective eval := by
    rw [injective_iff_map_eq_zero]; intro ⟨h, hh⟩ heval; apply Subtype.ext; funext s; change h s = 0
    let s₁ : ℤ := if σ₁ then 1 else -1; let s₂ : ℤ := if σ₂ then 1 else -1
    have hs₁_sq : s₁ * s₁ = 1 := by cases σ₁ <;> decide
    have hs₂_sq : s₂ * s₂ = 1 := by cases σ₂ <;> decide
    let u₁ : ChamonSite αx αy αz := (1, (s₁ : ZMod (2 * αy)), 0)
    let u₂ : ChamonSite αx αy αz := (0, 1, (s₂ : ZMod (2 * αz)))
    have hu₁_eq : u₁ = exPlus + (if σ₁ then eyPlus else eyMinus) := by
      cases σ₁ <;> ext <;> simp [u₁, s₁, exPlus_def, eyPlus_def, eyMinus_def]
    have hu₂_eq : u₂ = eyPlus + (if σ₂ then ezPlus else ezMinus) := by
      cases σ₂ <;> ext <;> simp [u₂, s₂, eyPlus_def, ezPlus_def, ezMinus_def]
    have hu₁_par : siteParity u₁ = 0 := by
      rw [hu₁_eq]; cases σ₁
      · exact parity_add_odd siteParity_exPlus siteParity_eyMinus
      · exact parity_add_odd siteParity_exPlus siteParity_eyPlus
    have hu₂_par : siteParity u₂ = 0 := by
      rw [hu₂_eq]; cases σ₂
      · exact parity_add_odd siteParity_eyPlus siteParity_ezMinus
      · exact parity_add_odd siteParity_eyPlus siteParity_ezPlus
    have hh₁ : ∀ t, h ⟨t.1 + u₁, by rw [map_add, t.2, hu₁_par, add_zero]⟩ = h t := fun t => by
      have ht := congrFun (LinearMap.mem_ker.mp hh.1) t
      cases σ₁ <;>
        ( simp only [Bool.false_eq_true, ↓reduceIte, diffXYMinus_apply, diffXYPlus_apply,
            Pi.zero_apply] at ht
          exact (apply_subtype_eq h (congrArg (t.1 + ·) hu₁_eq)).trans
            ((zmod2_add_eq_zero_iff _ _).mp ht) )
    have hh₂ : ∀ t, h ⟨t.1 + u₂, by rw [map_add, t.2, hu₂_par, add_zero]⟩ = h t := fun t => by
      have ht := congrFun (LinearMap.mem_ker.mp hh.2) t
      cases σ₂ <;>
        ( simp only [Bool.false_eq_true, ↓reduceIte, diffYZMinus_apply, diffYZPlus_apply,
            Pi.zero_apply] at ht
          exact (apply_subtype_eq h (congrArg (t.1 + ·) hu₂_eq)).trans
            ((zmod2_add_eq_zero_iff _ _).mp ht) )
    let e2x : ChamonSite αx αy αz := (2, 0, 0)
    have he2x_par : siteParity e2x = 0 := by
      rw [siteParity_mk]; simp only [map_zero, add_zero, map_ofNat]; decide
    have h_αx : ∀ t, h ⟨t.1 + (αx : ℤ) • e2x, by
        rw [map_add, map_zsmul, t.2, he2x_par, smul_zero, add_zero]⟩ = h t := fun t =>
      apply_subtype_eq h (by
        have h0 : (αx : ℤ) • e2x = 0 := by
          ext
          · exact zsmul_two_self αx
          · simp [e2x]
          · simp [e2x]
        rw [h0, add_zero])
    have h_αy : ∀ t, h ⟨t.1 + (αy : ℤ) • e2x, by
        rw [map_add, map_zsmul, t.2, he2x_par, smul_zero, add_zero]⟩ = h t := fun t => by
      have hEq : (αy : ℤ) • e2x = (2 * αy : ℤ) • u₁ := by
        ext
        · simp [e2x, u₁, zsmul_eq_mul]; ring
        · simp only [e2x, u₁, Prod.smul_mk, smul_zero]; exact (zsmul_two_mul_self αy _).symm
        · simp [e2x, u₁]
      exact shift_inv_of_eq (parity_zsmul he2x_par _) (parity_zsmul hu₁_par _) hEq
        (shift_inv_zsmul hu₁_par hh₁ _) t
    have h_αz : ∀ t, h ⟨t.1 + (αz : ℤ) • e2x, parity_add_zsmul t he2x_par _⟩ = h t := fun t => by
      have hEq : (αz : ℤ) • e2x = (2 * αz : ℤ) • u₁ + (-2 * αz * s₁ : ℤ) • u₂ := by
        ext
        · simp [e2x, u₁, u₂, zsmul_eq_mul]; ring
        · simp [e2x, u₁, u₂, zsmul_eq_mul]
        · simp only [e2x, u₁, u₂, Prod.smul_mk, Prod.mk_add_mk, smul_zero, zero_add]
          rw [show (-2 * (αz : ℤ) * s₁) = (-s₁) * (2 * αz : ℤ) by ring, mul_smul,
            zsmul_two_mul_self αz, smul_zero]
      have hz1 := parity_zsmul hu₁_par (2 * αz : ℤ)
      have hz2 := parity_zsmul hu₂_par (-2 * αz * s₁ : ℤ)
      exact shift_inv_of_eq (parity_zsmul he2x_par _) (by rw [map_add, hz1, hz2, add_zero]) hEq
        (shift_inv_add hz1 hz2 (shift_inv_zsmul hu₁_par hh₁ _) (shift_inv_zsmul hu₂_par hh₂ _)) t
    have h_g := shift_inv_gcd he2x_par (shift_inv_gcd he2x_par h_αx h_αy) h_αz
    let kz : ℤ := -s₂ * (s.1.2.2.val : ℤ)
    let t₁ : ChamonStabSite αx αy αz :=
      ⟨s.1 + kz • u₂, by rw [map_add, map_zsmul, s.2, hu₂_par, smul_zero, add_zero]⟩
    have ht₁_z : t₁.1.2.2 = 0 := cancel_sign_coord s₂ hs₂_sq s.1.2.2
    let ky : ℤ := -s₁ * (t₁.1.2.1.val : ℤ)
    let t₂ : ChamonStabSite αx αy αz :=
      ⟨t₁.1 + ky • u₁, by rw [map_add, map_zsmul, t₁.2, hu₁_par, smul_zero, add_zero]⟩
    have ht₂_y : t₂.1.2.1 = 0 := cancel_sign_coord s₁ hs₁_sq t₁.1.2.1
    have ht₂_z : t₂.1.2.2 = 0 := by
      change t₁.1.2.2 + ky • (0 : ZMod (2 * αz)) = 0; rw [smul_zero, add_zero, ht₁_z]
    have hx_odd : t₂.1.1.val % 2 = 1 := by
      have hp := t₂.2
      rw [show t₂.1 = (t₂.1.1, 0, 0) from Prod.ext rfl (Prod.ext ht₂_y ht₂_z), siteParity_mk,
        map_zero, map_zero, add_zero, add_zero, ← ZMod.natCast_zmod_val t₂.1.1, map_natCast] at hp
      have hv := congrArg ZMod.val hp; rwa [ZMod.val_natCast] at hv
    let m : ℕ := t₂.1.1.val / 2; let q : ℕ := m / g; let r : ℕ := m % g
    let base : ChamonStabSite αx αy αz :=
      ⟨(((2 * r + 1 : ℕ) : ZMod (2 * αx)), 0, 0), odd_x_siteParity r⟩
    have ht₂_eq : t₂.1 = base.1 + (q : ℤ) • ((g : ℤ) • e2x) := by
      ext
      · change t₂.1.1 =
          ((2 * r + 1 : ℕ) : ZMod (2 * αx)) + (q : ℤ) • ((g : ℤ) • (2 : ZMod (2 * αx)))
        have hdiv : q * g + r = m := by rw [mul_comm]; exact Nat.div_add_mod m g
        have hm_eq : t₂.1.1.val = (2 * r + 1) + q * g * 2 := by omega
        rw [← ZMod.natCast_zmod_val t₂.1.1, hm_eq]
        simp only [zsmul_eq_mul, Int.cast_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; ring
      · simp [base, e2x, ht₂_y]
      · simp [base, e2x, ht₂_z]
    calc h s = h t₁ := (shift_inv_zsmul hu₂_par hh₂ kz s).symm
      _ = h t₂ := (shift_inv_zsmul hu₁_par hh₁ ky t₁).symm
      _ = h ⟨base.1 + (q : ℤ) • ((g : ℤ) • e2x), by
            rw [map_add, map_zsmul, map_zsmul, base.2, he2x_par, smul_zero, smul_zero, add_zero]⟩ :=
          apply_subtype_eq h ht₂_eq
      _ = h base := shift_inv_zsmul (by rw [map_zsmul, he2x_par, smul_zero]) h_g (q : ℤ) base
      _ = 0 := congrFun heval ⟨r, Nat.mod_lt m hg_pos⟩
  exact (LinearMap.finrank_le_finrank_of_injective hinj).trans_eq (Module.finrank_fin_fun (ZMod 2))

/-! ### Section 3: 4-step kernel filtration upper bound -/

private lemma finrank_le_of_domRestrict {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] (S : Submodule (ZMod 2) V) (T : V →ₗ[ZMod 2] V)
    (W₁ W₂ : Submodule (ZMod 2) V)
    (hker : S ⊓ LinearMap.ker T ≤ W₁) (hrange : LinearMap.range (T.domRestrict S) ≤ W₂) :
    Module.finrank (ZMod 2) S ≤ Module.finrank (ZMod 2) W₁ + Module.finrank (ZMod 2) W₂ := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (T.domRestrict S)
  let φ : LinearMap.ker (T.domRestrict S) →ₗ[ZMod 2] W₁ :=
    { toFun := fun x => ⟨x.1.1, hker ⟨x.1.2, x.2⟩⟩
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have h1 := LinearMap.finrank_le_finrank_of_injective (f := φ) fun x y hxy =>
    Subtype.ext (Subtype.ext (by simpa [φ] using congrArg Subtype.val hxy))
  have h2 := Submodule.finrank_mono hrange
  omega

/-- **4-step kernel filtration upper bound**: the $\mathbb{F}_2$-dimension of the stabilizer
redundancy kernel `LinearMap.ker (chamonStabMap αx αy αz)` is at most
$4 \gcd(\gcd(\alpha_x, \alpha_y), \alpha_z)$. -/
theorem finrank_ker_chamonStabMap_le (αx αy αz : ℕ) [NeZero αx] [NeZero αy] [NeZero αz] :
    Module.finrank (ZMod 2) (LinearMap.ker (chamonStabMap αx αy αz)) ≤
      4 * Nat.gcd (Nat.gcd αx αy) αz := by
  set K := LinearMap.ker (chamonStabMap αx αy αz)
  set D₁ := diffXYPlus αx αy αz; set D₂ := diffXYMinus αx αy αz
  set E₁ := diffYZPlus αx αy αz; set E₂ := diffYZMinus αx αy αz
  set K₀ := K ⊓ LinearMap.ker D₁; set K₁ := LinearMap.range (D₁.domRestrict K)
  have htop := finrank_le_of_domRestrict K D₁ K₀ K₁ le_rfl le_rfl
  have hK₀ : Module.finrank (ZMod 2) K₀ ≤
      Module.finrank (ZMod 2) (invSubspace αx αy αz true true) +
      Module.finrank (ZMod 2) (invSubspace αx αy αz true false) := by
    refine finrank_le_of_domRestrict K₀ E₁ _ _ (fun f ⟨⟨_, hD₁⟩, hE₁⟩ => ⟨hD₁, hE₁⟩) ?_
    rintro _ ⟨⟨f, hfK, hfD₁⟩, rfl⟩
    refine ⟨LinearMap.mem_ker.mpr ?_,
      LinearMap.mem_ker.mpr (diffYZMinus_diffYZPlus_eq_zero_of_mem_ker hfK)⟩
    change D₁ (E₁ f) = 0; rw [diffXYPlus_diffYZPlus_comm, LinearMap.mem_ker.mp hfD₁, map_zero]
  have hK₁ : Module.finrank (ZMod 2) K₁ ≤
      Module.finrank (ZMod 2) (invSubspace αx αy αz false true) +
      Module.finrank (ZMod 2) (invSubspace αx αy αz false false) := by
    refine finrank_le_of_domRestrict K₁ E₁ _ _ ?_ ?_
    · rintro _ ⟨⟨⟨f, hfK⟩, rfl⟩, hE₁⟩
      exact ⟨LinearMap.mem_ker.mpr (diffXYMinus_diffXYPlus_eq_zero_of_mem_ker hfK), hE₁⟩
    · rintro _ ⟨⟨_, ⟨f, hfK⟩, rfl⟩, rfl⟩
      refine ⟨LinearMap.mem_ker.mpr ?_, LinearMap.mem_ker.mpr ?_⟩
      · change D₂ (E₁ (D₁ f)) = 0
        rw [diffXYMinus_diffYZPlus_comm, diffXYMinus_diffXYPlus_eq_zero_of_mem_ker hfK, map_zero]
      · change E₂ (E₁ (D₁ f)) = 0
        rw [← diffXYPlus_diffYZPlus_comm, ← diffXYPlus_diffYZMinus_comm,
          diffYZMinus_diffYZPlus_eq_zero_of_mem_ker hfK, map_zero]
  have b1 := finrank_invSubspace_le αx αy αz true true
  have b2 := finrank_invSubspace_le αx αy αz true false
  have b3 := finrank_invSubspace_le αx αy αz false true
  have b4 := finrank_invSubspace_le αx αy αz false false
  omega

/-! ### Section 4: Axis-permutation symmetry of `ker (chamonStabMap)` -/

private lemma zmod2_four_trans {a b c d e f : ZMod 2}
    (h1 : a + b + c + d = 0) (h2 : c + d + e + f = 0) : a + b + e + f = 0 := by
  have h2z : (2 : ZMod 2) = 0 := rfl
  calc a + b + e + f = (a + b + c + d) + (c + d + e + f) - 2 * (c + d) := by ring
    _ = 0 := by rw [h1, h2, h2z]; ring

private lemma finrank_ker_le_of_sw {αx αy αz αx' αy' αz' : ℕ}
    [NeZero αx] [NeZero αy] [NeZero αz] [NeZero αx'] [NeZero αy'] [NeZero αz']
    (sw : ChamonStabSite αx' αy' αz' → ChamonStabSite αx αy αz) (hsurj : Function.Surjective sw)
    (hmem : ∀ f ∈ LinearMap.ker (chamonStabMap αx αy αz),
      (fun s => f (sw s)) ∈ LinearMap.ker (chamonStabMap αx' αy' αz')) :
    Module.finrank (ZMod 2) (LinearMap.ker (chamonStabMap αx αy αz)) ≤
      Module.finrank (ZMod 2) (LinearMap.ker (chamonStabMap αx' αy' αz')) := by
  let φ : LinearMap.ker (chamonStabMap αx αy αz) →ₗ[ZMod 2]
      LinearMap.ker (chamonStabMap αx' αy' αz') :=
    { toFun := fun x => ⟨fun s => x.1 (sw s), hmem x.1 x.2⟩
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  refine LinearMap.finrank_le_finrank_of_injective (f := φ) fun x y hxy =>
    Subtype.ext <| funext fun s => ?_
  obtain ⟨t, rfl⟩ := hsurj s
  exact congrFun (congrArg Subtype.val hxy) t

private lemma finrank_ker_chamonStabMap_swap_xy_le (αx αy αz : ℕ)
    [NeZero αx] [NeZero αy] [NeZero αz] :
    Module.finrank (ZMod 2) (LinearMap.ker (chamonStabMap αx αy αz)) ≤
      Module.finrank (ZMod 2) (LinearMap.ker (chamonStabMap αy αx αz)) := by
  have hpar : ∀ p : ChamonSite αx αy αz,
      siteParity (αx := αy) (αy := αx) (αz := αz) (p.2.1, p.1, p.2.2) = siteParity p := by
    rintro ⟨x, y, z⟩; simp only [siteParity_mk]; ring
  let sw : ChamonStabSite αy αx αz → ChamonStabSite αx αy αz := fun s =>
    ⟨(s.1.2.1, s.1.1, s.1.2.2), by
      have := hpar (s.1.2.1, s.1.1, s.1.2.2); simpa [s.2] using this.symm⟩
  refine finrank_ker_le_of_sw sw (fun s => ⟨⟨(s.1.2.1, s.1.1, s.1.2.2), by rw [hpar, s.2]⟩, rfl⟩)
    fun f hf => ?_
  rw [mem_ker_chamonStabMap_iff] at hf ⊢; intro d
  let d' : ChamonData αx αy αz := ⟨(d.1.2.1, d.1.1, d.1.2.2), by
    have := hpar (d.1.2.1, d.1.1, d.1.2.2); simpa [d.2] using this.symm⟩
  obtain ⟨hX, hZ⟩ := hf d'
  have st : ∀ e e' he he', (sw ⟨d.1 + e, parity_data_add_step d e he⟩).1 = d'.1 + e' →
      f (sw ⟨d.1 + e, parity_data_add_step d e he⟩) =
        f ⟨d'.1 + e', parity_data_add_step d' e' he'⟩ := fun _ _ _ _ h => apply_subtype_eq f h
  rw [st exPlus eyPlus siteParity_exPlus siteParity_eyPlus
      (by ext <;> simp [sw, d', exPlus_def, eyPlus_def]),
    st exMinus eyMinus siteParity_exMinus siteParity_eyMinus
      (by ext <;> simp [sw, d', exMinus_def, eyMinus_def]),
    st eyPlus exPlus siteParity_eyPlus siteParity_exPlus
      (by ext <;> simp [sw, d', exPlus_def, eyPlus_def]),
    st eyMinus exMinus siteParity_eyMinus siteParity_exMinus
      (by ext <;> simp [sw, d', exMinus_def, eyMinus_def]),
    st ezPlus ezPlus siteParity_ezPlus siteParity_ezPlus
      (by ext <;> simp [sw, d', ezPlus_def]),
    st ezMinus ezMinus siteParity_ezMinus siteParity_ezMinus
      (by ext <;> simp [sw, d', ezMinus_def])]
  exact ⟨by convert hX using 1; ring, zmod2_four_trans hX hZ⟩

/-- Swapping the $x$- and $y$-axes preserves `finrank (LinearMap.ker (chamonStabMap αx αy αz))`. -/
theorem finrank_ker_chamonStabMap_swap_xy (αx αy αz : ℕ) [NeZero αx] [NeZero αy] [NeZero αz] :
    Module.finrank (ZMod 2) (LinearMap.ker (chamonStabMap αx αy αz)) =
      Module.finrank (ZMod 2) (LinearMap.ker (chamonStabMap αy αx αz)) :=
  le_antisymm (finrank_ker_chamonStabMap_swap_xy_le αx αy αz)
    (finrank_ker_chamonStabMap_swap_xy_le αy αx αz)

private lemma finrank_ker_chamonStabMap_swap_yz_le (αx αy αz : ℕ)
    [NeZero αx] [NeZero αy] [NeZero αz] :
    Module.finrank (ZMod 2) (LinearMap.ker (chamonStabMap αx αy αz)) ≤
      Module.finrank (ZMod 2) (LinearMap.ker (chamonStabMap αx αz αy)) := by
  have hpar : ∀ p : ChamonSite αx αy αz,
      siteParity (αx := αx) (αy := αz) (αz := αy) (p.1, p.2.2, p.2.1) = siteParity p := by
    rintro ⟨x, y, z⟩; simp only [siteParity_mk]; ring
  let sw : ChamonStabSite αx αz αy → ChamonStabSite αx αy αz := fun s =>
    ⟨(s.1.1, s.1.2.2, s.1.2.1), by
      have := hpar (s.1.1, s.1.2.2, s.1.2.1); simpa [s.2] using this.symm⟩
  refine finrank_ker_le_of_sw sw (fun s => ⟨⟨(s.1.1, s.1.2.2, s.1.2.1), by rw [hpar, s.2]⟩, rfl⟩)
    fun f hf => ?_
  rw [mem_ker_chamonStabMap_iff] at hf ⊢; intro d
  let d' : ChamonData αx αy αz := ⟨(d.1.1, d.1.2.2, d.1.2.1), by
    have := hpar (d.1.1, d.1.2.2, d.1.2.1); simpa [d.2] using this.symm⟩
  obtain ⟨hX, hZ⟩ := hf d'
  have st : ∀ e e' he he', (sw ⟨d.1 + e, parity_data_add_step d e he⟩).1 = d'.1 + e' →
      f (sw ⟨d.1 + e, parity_data_add_step d e he⟩) =
        f ⟨d'.1 + e', parity_data_add_step d' e' he'⟩ := fun _ _ _ _ h => apply_subtype_eq f h
  rw [st exPlus exPlus siteParity_exPlus siteParity_exPlus
      (by ext <;> simp [sw, d', exPlus_def]),
    st exMinus exMinus siteParity_exMinus siteParity_exMinus
      (by ext <;> simp [sw, d', exMinus_def]),
    st eyPlus ezPlus siteParity_eyPlus siteParity_ezPlus
      (by ext <;> simp [sw, d', eyPlus_def, ezPlus_def]),
    st eyMinus ezMinus siteParity_eyMinus siteParity_ezMinus
      (by ext <;> simp [sw, d', eyMinus_def, ezMinus_def]),
    st ezPlus eyPlus siteParity_ezPlus siteParity_eyPlus
      (by ext <;> simp [sw, d', eyPlus_def, ezPlus_def]),
    st ezMinus eyMinus siteParity_ezMinus siteParity_eyMinus
      (by ext <;> simp [sw, d', eyMinus_def, ezMinus_def])]
  exact ⟨zmod2_four_trans hX hZ, by convert hZ using 1; ring⟩

/-- Swapping the $y$- and $z$-axes preserves `finrank (LinearMap.ker (chamonStabMap αx αy αz))`. -/
theorem finrank_ker_chamonStabMap_swap_yz (αx αy αz : ℕ) [NeZero αx] [NeZero αy] [NeZero αz] :
    Module.finrank (ZMod 2) (LinearMap.ker (chamonStabMap αx αy αz)) =
      Module.finrank (ZMod 2) (LinearMap.ker (chamonStabMap αx αz αy)) :=
  le_antisymm (finrank_ker_chamonStabMap_swap_yz_le αx αy αz)
    (finrank_ker_chamonStabMap_swap_yz_le αx αz αy)

/-- Swapping the $x$- and $z$-axes preserves `finrank (LinearMap.ker (chamonStabMap αx αy αz))`. -/
theorem finrank_ker_chamonStabMap_swap_xz (αx αy αz : ℕ) [NeZero αx] [NeZero αy] [NeZero αz] :
    Module.finrank (ZMod 2) (LinearMap.ker (chamonStabMap αx αy αz)) =
      Module.finrank (ZMod 2) (LinearMap.ker (chamonStabMap αz αy αx)) := by
  rw [finrank_ker_chamonStabMap_swap_xy, finrank_ker_chamonStabMap_swap_yz,
    finrank_ker_chamonStabMap_swap_xy]

/-! ### Section 5: Symplectic dimension, codespace dimension, and centralizer spanning -/

/-- The $\mathbb{F}_2$-linear syndrome map sending a symplectic vector $(a, b)$ to its
commutation syndrome $s \mapsto \langle (x_s, z_s), (a, b) \rangle_{\mathrm{symp}}$ with every
Chamon stabilizer generator $S_s$. -/
def chamonSyndromeMap (αx αy αz : ℕ) [NeZero αx] [NeZero αy] [NeZero αz] :
    ((ChamonData αx αy αz → ZMod 2) × (ChamonData αx αy αz → ZMod 2)) →ₗ[ZMod 2]
      (ChamonStabSite αx αy αz → ZMod 2) where
  toFun v s := symplecticPairing (stabXVec s) (stabZVec s) v.1 v.2
  map_add' u v := by
    ext s; simp only [symplecticPairing_def, Prod.fst_add, Prod.snd_add, dotProduct_add,
      Pi.add_apply]; ring
  map_smul' c v := by
    ext s; simp only [symplecticPairing_def, Prod.smul_fst, Prod.smul_snd, dotProduct_smul,
      Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

@[simp] theorem chamonSyndromeMap_apply {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (v : (ChamonData αx αy αz → ZMod 2) × (ChamonData αx αy αz → ZMod 2))
    (s : ChamonStabSite αx αy αz) :
    chamonSyndromeMap αx αy αz v s = symplecticPairing (stabXVec s) (stabZVec s) v.1 v.2 := by rfl

private lemma sum_dotProduct_eq {ι κ R : Type*} [Fintype κ] [CommSemiring R]
    (S : Finset ι) (u : ι → κ → R) (v : κ → R) :
    (∑ i ∈ S, u i) ⬝ᵥ v = ∑ i ∈ S, u i ⬝ᵥ v := by
  simp only [dotProduct, Finset.sum_apply, Finset.sum_mul]; exact Finset.sum_comm

private lemma symplecticPairing_sum_left {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    {ι : Type*} (S : Finset ι) (u₁ u₂ : ι → ChamonData αx αy αz → ZMod 2)
    (a b : ChamonData αx αy αz → ZMod 2) :
    symplecticPairing (∑ i ∈ S, u₁ i) (∑ i ∈ S, u₂ i) a b =
      ∑ i ∈ S, symplecticPairing (u₁ i) (u₂ i) a b := by
  simp only [symplecticPairing_def, sum_dotProduct_eq, Finset.sum_add_distrib]

private lemma symplecticPairing_stabSpace_of_mem_ker {αx αy αz : ℕ}
    [NeZero αx] [NeZero αy] [NeZero αz]
    {u v : (ChamonData αx αy αz → ZMod 2) × (ChamonData αx αy αz → ZMod 2)}
    (hu : u ∈ chamonStabSpace αx αy αz) (hv : v ∈ LinearMap.ker (chamonSyndromeMap αx αy αz)) :
    symplecticPairing u.1 u.2 v.1 v.2 = 0 := by
  obtain ⟨R, rfl⟩ := mem_chamonStabSpace_iff.mp hu
  rw [symplecticPairing_sum_left]
  exact Finset.sum_eq_zero fun s _ => by
    simpa [chamonSyndromeMap_apply] using congrFun (LinearMap.mem_ker.mp hv) s

/-- The stabilizer subspace is isotropic: `chamonStabSpace ≤ ker chamonSyndromeMap`. -/
theorem chamonStabSpace_le_ker_chamonSyndromeMap (αx αy αz : ℕ)
    [NeZero αx] [NeZero αy] [NeZero αz] :
    chamonStabSpace αx αy αz ≤ LinearMap.ker (chamonSyndromeMap αx αy αz) := by
  intro v hv; obtain ⟨R, rfl⟩ := mem_chamonStabSpace_iff.mp hv
  rw [LinearMap.mem_ker]; funext s
  rw [chamonSyndromeMap_apply, symplecticPairing_comm, symplecticPairing_sum_left]
  exact Finset.sum_eq_zero fun s' _ => symplecticPairing_stab_stab s' s

/-- Exact symplectic orthogonal dimension identity:
`finrank (ker chamonSyndromeMap) + finrank (chamonStabSpace) = 2 * (4 * αx * αy * αz)`. -/
theorem finrank_ker_chamonSyndromeMap_add_finrank_stabSpace (αx αy αz : ℕ)
    [NeZero αx] [NeZero αy] [NeZero αz] :
    Module.finrank (ZMod 2) (LinearMap.ker (chamonSyndromeMap αx αy αz)) +
      Module.finrank (ZMod 2) (chamonStabSpace αx αy αz) = 2 * (4 * αx * αy * αz) := by
  let W := chamonStabSpace αx αy αz
  let B : ((ChamonData αx αy αz → ZMod 2) × (ChamonData αx αy αz → ZMod 2)) →ₗ[ZMod 2]
      Module.Dual (ZMod 2)
        ((ChamonData αx αy αz → ZMod 2) × (ChamonData αx αy αz → ZMod 2)) :=
    { toFun := fun v =>
        { toFun := fun u => symplecticPairing u.1 u.2 v.1 v.2
          map_add' := fun u₁ u₂ => by
            simp only [symplecticPairing_def, Prod.fst_add, Prod.snd_add, add_dotProduct]; ring
          map_smul' := fun c u => by
            simp only [symplecticPairing_def, Prod.smul_fst, Prod.smul_snd, smul_dotProduct,
              smul_eq_mul, RingHom.id_apply]; ring }
      map_add' := fun v₁ v₂ => LinearMap.ext fun u => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, symplecticPairing_def,
          Prod.fst_add, Prod.snd_add, dotProduct_add]; ring
      map_smul' := fun c v => LinearMap.ext fun u => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, symplecticPairing_def,
          Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul, RingHom.id_apply]; ring }
  have hB_inj : Function.Injective B := by
    rw [injective_iff_map_eq_zero]; intro v hv
    obtain ⟨h1, h2⟩ := symplecticPairing_nondegenerate
      fun (a' b' : ChamonData αx αy αz → ZMod 2) => by
        rw [symplecticPairing_comm]; exact LinearMap.congr_fun hv (a', b')
    exact Prod.ext h1 h2
  have hB_surj : Function.Surjective B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp hB_inj
  let R := W.subtype.dualMap.comp B
  have hR_surj : Function.Surjective R := by
    obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective W.subtype (Submodule.ker_subtype W)
    intro φ; obtain ⟨v, hv⟩ := hB_surj (φ.comp π)
    refine ⟨v, LinearMap.ext fun u => ?_⟩
    change B v u.1 = φ u; rw [hv]
    have hπu : π (W.subtype u) = u := by simpa using LinearMap.congr_fun hπ u
    change φ (π (W.subtype u)) = φ u; rw [hπu]
  have hker_eq : LinearMap.ker R = LinearMap.ker (chamonSyndromeMap αx αy αz) := by
    ext v; constructor
    · intro hv; rw [LinearMap.mem_ker]; funext s
      have hs_mem : (stabXVec s, stabZVec s) ∈ W := mem_chamonStabSpace_iff.mpr ⟨{s}, by simp⟩
      simpa [R, B, chamonSyndromeMap_apply] using
        LinearMap.congr_fun (LinearMap.mem_ker.mp hv) ⟨(stabXVec s, stabZVec s), hs_mem⟩
    · intro hv; rw [LinearMap.mem_ker]
      exact LinearMap.ext fun u => symplecticPairing_stabSpace_of_mem_ker u.2 hv
  have hrn := LinearMap.finrank_range_add_finrank_ker R
  have hV : Module.finrank (ZMod 2)
      ((ChamonData αx αy αz → ZMod 2) × (ChamonData αx αy αz → ZMod 2)) =
      2 * (4 * αx * αy * αz) := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, card_chamonData]; ring
  rw [LinearMap.range_eq_top.mpr hR_surj, finrank_top, Subspace.dual_finrank_eq, hker_eq, hV] at hrn
  dsimp only [W] at hrn; omega

/-- Linear map combining `m` pairs of symplectic vectors `(a k, b k)` and `(c k, d k)`. -/
def logicalSpanMap {αx αy αz m : ℕ} (a b c d : Fin m → ChamonData αx αy αz → ZMod 2) :
    ((Fin m → ZMod 2) × (Fin m → ZMod 2)) →ₗ[ZMod 2]
      ((ChamonData αx αy αz → ZMod 2) × (ChamonData αx αy αz → ZMod 2)) where
  toFun xz :=
    (∑ k : Fin m, xz.1 k • a k + ∑ k : Fin m, xz.2 k • c k,
     ∑ k : Fin m, xz.1 k • b k + ∑ k : Fin m, xz.2 k • d k)
  map_add' u v := by
    ext p <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib] <;> ring
  map_smul' r u := by
    ext p <;> simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Finset.sum_apply,
      Pi.add_apply, smul_eq_mul, mul_add, Finset.mul_sum, RingHom.id_apply, mul_assoc]

@[simp] theorem logicalSpanMap_apply {αx αy αz m : ℕ}
    (a b c d : Fin m → ChamonData αx αy αz → ZMod 2) (xz : (Fin m → ZMod 2) × (Fin m → ZMod 2)) :
    logicalSpanMap a b c d xz =
      (∑ k : Fin m, xz.1 k • a k + ∑ k : Fin m, xz.2 k • c k,
       ∑ k : Fin m, xz.1 k • b k + ∑ k : Fin m, xz.2 k • d k) := by rfl

private lemma symplecticPairing_logicalSpanMap {αx αy αz m : ℕ}
    [NeZero αx] [NeZero αy] [NeZero αz]
    (a b c d : Fin m → ChamonData αx αy αz → ZMod 2)
    (xz : (Fin m → ZMod 2) × (Fin m → ZMod 2)) (u v : ChamonData αx αy αz → ZMod 2) :
    symplecticPairing (logicalSpanMap a b c d xz).1 (logicalSpanMap a b c d xz).2 u v =
      (∑ k : Fin m, xz.1 k * symplecticPairing (a k) (b k) u v) +
      (∑ k : Fin m, xz.2 k * symplecticPairing (c k) (d k) u v) := by
  simp only [logicalSpanMap_apply, symplecticPairing_def, add_dotProduct, sum_dotProduct_eq,
    smul_dotProduct, smul_eq_mul, mul_add, Finset.sum_add_distrib]; ring

private lemma logicalSpanMap_eq_zero_of_pairings {αx αy αz m : ℕ}
    [NeZero αx] [NeZero αy] [NeZero αz] {a b c d : Fin m → ChamonData αx αy αz → ZMod 2}
    (h_aa : ∀ k l, symplecticPairing (a k) (b k) (a l) (b l) = 0)
    (h_cc : ∀ k l, symplecticPairing (c k) (d k) (c l) (d l) = 0)
    (h_ac : ∀ k l, symplecticPairing (a k) (b k) (c l) (d l) = if k = l then 1 else 0)
    {xz : (Fin m → ZMod 2) × (Fin m → ZMod 2)}
    (hab : ∀ l, symplecticPairing (logicalSpanMap a b c d xz).1
      (logicalSpanMap a b c d xz).2 (a l) (b l) = 0)
    (hcd : ∀ l, symplecticPairing (logicalSpanMap a b c d xz).1
      (logicalSpanMap a b c d xz).2 (c l) (d l) = 0) : xz = 0 := by
  ext l
  · have h0 := hcd l; rw [symplecticPairing_logicalSpanMap] at h0; simpa [h_cc, h_ac] using h0
  · have h0 := hab l; rw [symplecticPairing_logicalSpanMap] at h0
    have hca : ∀ k, symplecticPairing (c k) (d k) (a l) (b l) = if l = k then 1 else 0 :=
      fun k => by rw [symplecticPairing_comm, h_ac]
    simpa [h_aa, hca, eq_comm] using h0

private lemma logicalSpanMap_injective_and_disjoint {αx αy αz m : ℕ}
    [NeZero αx] [NeZero αy] [NeZero αz] {a b c d : Fin m → ChamonData αx αy αz → ZMod 2}
    (hstab_ab : ∀ k s, symplecticPairing (stabXVec s) (stabZVec s) (a k) (b k) = 0)
    (hstab_cd : ∀ k s, symplecticPairing (stabXVec s) (stabZVec s) (c k) (d k) = 0)
    (h_aa : ∀ k l, symplecticPairing (a k) (b k) (a l) (b l) = 0)
    (h_cc : ∀ k l, symplecticPairing (c k) (d k) (c l) (d l) = 0)
    (h_ac : ∀ k l, symplecticPairing (a k) (b k) (c l) (d l) = if k = l then 1 else 0) :
    Function.Injective (logicalSpanMap a b c d) ∧
      chamonStabSpace αx αy αz ⊓ LinearMap.range (logicalSpanMap a b c d) = ⊥ ∧
      LinearMap.range (logicalSpanMap a b c d) ≤ LinearMap.ker (chamonSyndromeMap αx αy αz) := by
  have hrange_le :
      LinearMap.range (logicalSpanMap a b c d) ≤ LinearMap.ker (chamonSyndromeMap αx αy αz) := by
    rintro _ ⟨xz, rfl⟩; rw [LinearMap.mem_ker]; funext s
    rw [chamonSyndromeMap_apply, symplecticPairing_comm, symplecticPairing_logicalSpanMap]
    have h1 : ∀ k, symplecticPairing (a k) (b k) (stabXVec s) (stabZVec s) = 0 := fun k => by
      rw [symplecticPairing_comm]; exact hstab_ab k s
    have h2 : ∀ k, symplecticPairing (c k) (d k) (stabXVec s) (stabZVec s) = 0 := fun k => by
      rw [symplecticPairing_comm]; exact hstab_cd k s
    simp [h1, h2]
  have hmain : ∀ xz, logicalSpanMap a b c d xz ∈ chamonStabSpace αx αy αz → xz = 0 := fun xz hm =>
    logicalSpanMap_eq_zero_of_pairings h_aa h_cc h_ac
      (fun l => symplecticPairing_stabSpace_of_mem_ker (u := logicalSpanMap a b c d xz)
        (v := (a l, b l)) hm (by rw [LinearMap.mem_ker]; funext s; exact hstab_ab l s))
      (fun l => symplecticPairing_stabSpace_of_mem_ker (u := logicalSpanMap a b c d xz)
        (v := (c l, d l)) hm (by rw [LinearMap.mem_ker]; funext s; exact hstab_cd l s))
  refine ⟨?_, ?_, hrange_le⟩
  · rw [injective_iff_map_eq_zero]; intro xz hxz
    exact hmain xz (by rw [hxz]; exact Submodule.zero_mem _)
  · rw [eq_bot_iff]; rintro v ⟨hvS, xz, rfl⟩; rw [hmain xz hvS, map_zero]; rfl

/-- **Symplectic lower bound**: any `m` canonical commuting/anticommuting logical operator pairs
commuting with all Chamon stabilizers yield `m ≤ finrank (LinearMap.ker (chamonStabMap))`. -/
theorem le_finrank_ker_chamonStabMap_of_canonicalPairs {αx αy αz m : ℕ}
    [NeZero αx] [NeZero αy] [NeZero αz] (a b c d : Fin m → ChamonData αx αy αz → ZMod 2)
    (hstab_ab : ∀ k s, symplecticPairing (stabXVec s) (stabZVec s) (a k) (b k) = 0)
    (hstab_cd : ∀ k s, symplecticPairing (stabXVec s) (stabZVec s) (c k) (d k) = 0)
    (h_aa : ∀ k l, symplecticPairing (a k) (b k) (a l) (b l) = 0)
    (h_cc : ∀ k l, symplecticPairing (c k) (d k) (c l) (d l) = 0)
    (h_ac : ∀ k l, symplecticPairing (a k) (b k) (c l) (d l) = if k = l then 1 else 0) :
    m ≤ Module.finrank (ZMod 2) (LinearMap.ker (chamonStabMap αx αy αz)) := by
  obtain ⟨hinj, hdisj, hle⟩ :=
    logicalSpanMap_injective_and_disjoint hstab_ab hstab_cd h_aa h_cc h_ac
  have hsup_dim := Submodule.finrank_sup_add_finrank_inf_eq
    (chamonStabSpace αx αy αz) (LinearMap.range (logicalSpanMap a b c d))
  rw [hdisj, finrank_bot, add_zero] at hsup_dim
  have hL_dim : Module.finrank (ZMod 2) (LinearMap.range (logicalSpanMap a b c d)) = 2 * m := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_prod, Module.finrank_fin_fun (ZMod 2)]
    ring
  have hmono : Module.finrank (ZMod 2) (chamonStabSpace αx αy αz) + 2 * m ≤
      Module.finrank (ZMod 2) (LinearMap.ker (chamonSyndromeMap αx αy αz)) := by
    rw [← hL_dim, ← hsup_dim]
    exact Submodule.finrank_mono (sup_le (chamonStabSpace_le_ker_chamonSyndromeMap αx αy αz) hle)
  have horth := finrank_ker_chamonSyndromeMap_add_finrank_stabSpace αx αy αz
  have hrn := LinearMap.finrank_range_add_finrank_ker (chamonStabMap αx αy αz)
  rw [← chamonStabSpace_def, Module.finrank_fintype_fun_eq_card, card_chamonStabSite] at hrn
  omega

private lemma four_mul_gcd_le (αx αy αz : ℕ) [NeZero αx] [NeZero αy] [NeZero αz] :
    4 * Nat.gcd (Nat.gcd αx αy) αz ≤ 4 * αx * αy * αz := by
  have h1 : Nat.gcd (Nat.gcd αx αy) αz ≤ αx :=
    le_trans (Nat.gcd_le_left _ (Nat.gcd_pos_of_pos_left αy (Nat.pos_of_ne_zero (NeZero.ne αx))))
      (Nat.gcd_le_left αy (Nat.pos_of_ne_zero (NeZero.ne αx)))
  have h2 := Nat.le_mul_of_pos_right αx (Nat.pos_of_ne_zero (NeZero.ne αy))
  have h3 := Nat.le_mul_of_pos_right (αx * αy) (Nat.pos_of_ne_zero (NeZero.ne αz))
  calc 4 * Nat.gcd (Nat.gcd αx αy) αz ≤ 4 * (αx * αy * αz) :=
        Nat.mul_le_mul_left 4 (h1.trans (h2.trans h3))
    _ = 4 * αx * αy * αz := by ring

/-- Exact stabilizer kernel dimension `finrank (ker chamonStabMap) = 4 * gcd(gcd αx αy, αz)`
given the matching lower bound. -/
theorem finrank_ker_chamonStabMap_eq (αx αy αz : ℕ) [NeZero αx] [NeZero αy] [NeZero αz]
    (hge : 4 * Nat.gcd (Nat.gcd αx αy) αz ≤
      Module.finrank (ZMod 2) (LinearMap.ker (chamonStabMap αx αy αz))) :
    Module.finrank (ZMod 2) (LinearMap.ker (chamonStabMap αx αy αz)) =
      4 * Nat.gcd (Nat.gcd αx αy) αz :=
  le_antisymm (finrank_ker_chamonStabMap_le αx αy αz) hge

/-- Exact symplectic stabilizer rank `4 * αx * αy * αz - 4 * gcd(gcd αx αy, αz)`. -/
theorem finrank_chamonStabSpace_eq (αx αy αz : ℕ) [NeZero αx] [NeZero αy] [NeZero αz]
    (hge : 4 * Nat.gcd (Nat.gcd αx αy) αz ≤
      Module.finrank (ZMod 2) (LinearMap.ker (chamonStabMap αx αy αz))) :
    Module.finrank (ZMod 2) (chamonStabSpace αx αy αz) =
      4 * αx * αy * αz - 4 * Nat.gcd (Nat.gcd αx αy) αz := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (chamonStabMap αx αy αz)
  rw [← chamonStabSpace_def, Module.finrank_fintype_fun_eq_card, card_chamonStabSite,
    finrank_ker_chamonStabMap_eq αx αy αz hge] at hrn
  omega

/-- Exact cardinality of the Chamon stabilizer group
$|\mathcal{S}_{\mathcal{D}}| = 2^{4\alpha_x\alpha_y\alpha_z - 4\alpha}$. -/
theorem natCard_chamonStabilizer_eq (αx αy αz : ℕ) [NeZero αx] [NeZero αy] [NeZero αz]
    (hge : 4 * Nat.gcd (Nat.gcd αx αy) αz ≤
      Module.finrank (ZMod 2) (LinearMap.ker (chamonStabMap αx αy αz))) :
    Nat.card (chamonStabilizer αx αy αz) =
      2 ^ (4 * αx * αy * αz - 4 * Nat.gcd (Nat.gcd αx αy) αz) := by
  rw [natCard_chamonStabilizer_eq_card_stabSpace, Module.natCard_eq_pow_finrank (K := ZMod 2),
    Nat.card_zmod, finrank_chamonStabSpace_eq αx αy αz hge]

/-- **Bravyi codespace dimension formula**:
$\dim_{\mathbb{C}} \mathcal{C}(\mathcal{S}_{\mathcal{D}}) = 2^{4\alpha}$. -/
theorem finrank_stabilizerCodespace_chamon (αx αy αz : ℕ) [NeZero αx] [NeZero αy] [NeZero αz]
    (hge : 4 * Nat.gcd (Nat.gcd αx αy) αz ≤
      Module.finrank (ZMod 2) (LinearMap.ker (chamonStabMap αx αy αz))) :
    Module.finrank ℂ (stabilizerCodespace (chamonStabilizer αx αy αz)) =
      2 ^ (4 * Nat.gcd (Nat.gcd αx αy) αz) := by
  have hmul := QuantumCode.natCard_mul_finrank_stabilizerCodespace
    (isStabilizerSubgroup_chamonStabilizer αx αy αz)
  rw [natCard_chamonStabilizer_eq αx αy αz hge, card_chamonData] at hmul
  have hpow : 2 ^ (4 * αx * αy * αz - 4 * Nat.gcd (Nat.gcd αx αy) αz) *
      2 ^ (4 * Nat.gcd (Nat.gcd αx αy) αz) = 2 ^ (4 * αx * αy * αz) := by
    rw [← pow_add, Nat.sub_add_cancel (four_mul_gcd_le αx αy αz)]
  rw [← hpow] at hmul
  exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul

/-- Any realizable syndrome eigenspace $\mathcal{E}_r$ is linearly isomorphic to the $+1$
codespace $\mathcal{E}_1$ via left multiplication by a Pauli operator realizing syndrome $r$. -/
noncomputable def chamonCodespaceEquivEigenspace {αx αy αz : ℕ}
    [NeZero αx] [NeZero αy] [NeZero αz] (a₀ b₀ : ChamonData αx αy αz → ZMod 2) :
    stabilizerCodespace (chamonStabilizer αx αy αz) ≃ₗ[ℂ]
      chamonEigenspace (fun s =>
        (-1 : ℂ) ^ (symplecticPairing (stabXVec s) (stabZVec s) a₀ b₀).val) := by
  let U : Matrix (ChamonData αx αy αz → ZMod 2) (ChamonData αx αy αz → ZMod 2) ℂ :=
    (pauliHermUnitary a₀ b₀).1.1
  have hUU : U * U = 1 := by
    simp only [U, pauliHermUnitary_coe]; exact Matrix.pauliHermOp_mul_self a₀ b₀
  have hcomm : ∀ s : ChamonStabSite αx αy αz, (chamonStabGen s).1 * U =
      (-1 : ℂ) ^ (symplecticPairing (stabXVec s) (stabZVec s) a₀ b₀).val •
        (U * (chamonStabGen s).1) := fun s => by
    rw [chamonStabGen_def, chamonStabGenPauli_def]
    exact pauliHermUnitary_mul_comm (stabXVec s) (stabZVec s) a₀ b₀
  exact
    { toFun := fun ⟨ψ, hψ⟩ => ⟨U *ᵥ ψ, by
        rw [← chamonEigenspace_one_eq_stabilizerCodespace, mem_chamonEigenspace_iff] at hψ
        rw [mem_chamonEigenspace_iff]; intro s
        have hs : (chamonStabGen s).1 *ᵥ ψ = ψ := by simpa using hψ s
        rw [Matrix.mulVec_mulVec, hcomm s, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hs]⟩
      invFun := fun φ => ⟨U *ᵥ φ.1, by
        have hφ := mem_chamonEigenspace_iff.mp φ.2
        rw [← chamonEigenspace_one_eq_stabilizerCodespace, mem_chamonEigenspace_iff]; intro s
        have hsign : ((-1 : ℂ) ^ (symplecticPairing (stabXVec s) (stabZVec s) a₀ b₀).val) *
            ((-1 : ℂ) ^ (symplecticPairing (stabXVec s) (stabZVec s) a₀ b₀).val) = 1 := by
          rw [← mul_pow]; norm_num
        rw [one_smul, Matrix.mulVec_mulVec, hcomm s, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
          hφ s, Matrix.mulVec_smul, smul_smul, hsign, one_smul]⟩
      map_add' := fun ψ₁ ψ₂ => Subtype.ext (Matrix.mulVec_add U ψ₁.1 ψ₂.1)
      map_smul' := fun c ψ => Subtype.ext (Matrix.mulVec_smul U c ψ.1)
      left_inv := fun ψ => Subtype.ext (by
        change U *ᵥ (U *ᵥ ψ.1) = ψ.1; rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec])
      right_inv := fun φ => Subtype.ext (by
        change U *ᵥ (U *ᵥ φ.1) = φ.1; rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]) }

/-- **Bravyi eigenspace dimension for every realizable syndrome**:
$\dim_{\mathbb{C}} \mathcal{E}_r = 2^{4\alpha}$. -/
theorem finrank_chamonEigenspace_eq (αx αy αz : ℕ) [NeZero αx] [NeZero αy] [NeZero αz]
    (hge : 4 * Nat.gcd (Nat.gcd αx αy) αz ≤
      Module.finrank (ZMod 2) (LinearMap.ker (chamonStabMap αx αy αz)))
    (a₀ b₀ : ChamonData αx αy αz → ZMod 2) :
    Module.finrank ℂ (chamonEigenspace (fun s =>
        (-1 : ℂ) ^ (symplecticPairing (stabXVec s) (stabZVec s) a₀ b₀).val)) =
      2 ^ (4 * Nat.gcd (Nat.gcd αx αy) αz) := by
  rw [← (chamonCodespaceEquivEigenspace a₀ b₀).finrank_eq,
    finrank_stabilizerCodespace_chamon αx αy αz hge]

/-- **Centralizer spanning**: any $4\alpha$ canonical logical operator pairs commuting with all
stabilizers span the full symplectic centralizer modulo `chamonStabSpace`. -/
theorem chamonStabSpace_sup_logicalSpan_eq_ker {αx αy αz : ℕ}
    [NeZero αx] [NeZero αy] [NeZero αz]
    (a b c d : Fin (4 * Nat.gcd (Nat.gcd αx αy) αz) → ChamonData αx αy αz → ZMod 2)
    (hstab_ab : ∀ k s, symplecticPairing (stabXVec s) (stabZVec s) (a k) (b k) = 0)
    (hstab_cd : ∀ k s, symplecticPairing (stabXVec s) (stabZVec s) (c k) (d k) = 0)
    (h_aa : ∀ k l, symplecticPairing (a k) (b k) (a l) (b l) = 0)
    (h_cc : ∀ k l, symplecticPairing (c k) (d k) (c l) (d l) = 0)
    (h_ac : ∀ k l, symplecticPairing (a k) (b k) (c l) (d l) = if k = l then 1 else 0) :
    chamonStabSpace αx αy αz ⊔ LinearMap.range (logicalSpanMap a b c d) =
      LinearMap.ker (chamonSyndromeMap αx αy αz) := by
  obtain ⟨hinj, hdisj, hle⟩ :=
    logicalSpanMap_injective_and_disjoint hstab_ab hstab_cd h_aa h_cc h_ac
  have hge := le_finrank_ker_chamonStabMap_of_canonicalPairs a b c d
    hstab_ab hstab_cd h_aa h_cc h_ac
  have hstab := finrank_chamonStabSpace_eq αx αy αz hge
  have horth := finrank_ker_chamonSyndromeMap_add_finrank_stabSpace αx αy αz
  have hsup_dim := Submodule.finrank_sup_add_finrank_inf_eq
    (chamonStabSpace αx αy αz) (LinearMap.range (logicalSpanMap a b c d))
  rw [hdisj, finrank_bot, add_zero] at hsup_dim
  have hL_dim : Module.finrank (ZMod 2) (LinearMap.range (logicalSpanMap a b c d)) =
      2 * (4 * Nat.gcd (Nat.gcd αx αy) αz) := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_prod, Module.finrank_fin_fun (ZMod 2)]
    ring
  have hg_le := four_mul_gcd_le αx αy αz
  refine Submodule.eq_of_le_of_finrank_eq
    (sup_le (chamonStabSpace_le_ker_chamonSyndromeMap αx αy αz) hle) ?_
  omega

/-- **Trivial-pairing stabilizer criterion**: any symplectic vector commuting with all Chamon
stabilizers and all $8\alpha$ canonical logical generators must lie in `chamonStabSpace`. -/
theorem mem_chamonStabSpace_of_symplecticPairing_eq_zero {αx αy αz : ℕ}
    [NeZero αx] [NeZero αy] [NeZero αz]
    (a b c d : Fin (4 * Nat.gcd (Nat.gcd αx αy) αz) → ChamonData αx αy αz → ZMod 2)
    (hstab_ab : ∀ k s, symplecticPairing (stabXVec s) (stabZVec s) (a k) (b k) = 0)
    (hstab_cd : ∀ k s, symplecticPairing (stabXVec s) (stabZVec s) (c k) (d k) = 0)
    (h_aa : ∀ k l, symplecticPairing (a k) (b k) (a l) (b l) = 0)
    (h_cc : ∀ k l, symplecticPairing (c k) (d k) (c l) (d l) = 0)
    (h_ac : ∀ k l, symplecticPairing (a k) (b k) (c l) (d l) = if k = l then 1 else 0)
    (a' b' : ChamonData αx αy αz → ZMod 2)
    (hstab : ∀ s, symplecticPairing (stabXVec s) (stabZVec s) a' b' = 0)
    (hpair_ab : ∀ k, symplecticPairing (a k) (b k) a' b' = 0)
    (hpair_cd : ∀ k, symplecticPairing (c k) (d k) a' b' = 0) :
    (a', b') ∈ chamonStabSpace αx αy αz := by
  have hker : (a', b') ∈ LinearMap.ker (chamonSyndromeMap αx αy αz) := by
    rw [LinearMap.mem_ker]; funext s; exact hstab s
  rw [← chamonStabSpace_sup_logicalSpan_eq_ker a b c d hstab_ab hstab_cd h_aa h_cc h_ac,
    Submodule.mem_sup] at hker
  obtain ⟨u, hu, _, ⟨xz, rfl⟩, huv⟩ := hker
  have hpair : ∀ x y : ChamonData αx αy αz → ZMod 2,
      (∀ s, symplecticPairing (stabXVec s) (stabZVec s) x y = 0) →
      symplecticPairing x y a' b' = 0 →
      symplecticPairing (logicalSpanMap a b c d xz).1 (logicalSpanMap a b c d xz).2 x y = 0 := by
    intro x y hxs hxy
    have hu0 := symplecticPairing_stabSpace_of_mem_ker hu
      (show (x, y) ∈ LinearMap.ker (chamonSyndromeMap αx αy αz) by
        rw [LinearMap.mem_ker]; funext s; exact hxs s)
    have htot : symplecticPairing (u + logicalSpanMap a b c d xz).1
        (u + logicalSpanMap a b c d xz).2 x y = 0 := by
      rw [huv, symplecticPairing_comm]; exact hxy
    have hadd : symplecticPairing (u + logicalSpanMap a b c d xz).1
        (u + logicalSpanMap a b c d xz).2 x y = symplecticPairing u.1 u.2 x y +
        symplecticPairing (logicalSpanMap a b c d xz).1 (logicalSpanMap a b c d xz).2 x y := by
      simp only [symplecticPairing_def, Prod.fst_add, Prod.snd_add, add_dotProduct]; ring
    rwa [hadd, hu0, zero_add] at htot
  have hxz : xz = 0 := logicalSpanMap_eq_zero_of_pairings h_aa h_cc h_ac
    (fun l => hpair (a l) (b l) (hstab_ab l) (hpair_ab l))
    (fun l => hpair (c l) (d l) (hstab_cd l) (hpair_cd l))
  rw [hxz, map_zero, add_zero] at huv; rwa [← huv]

end

end Papers.arxiv_2303_05267
