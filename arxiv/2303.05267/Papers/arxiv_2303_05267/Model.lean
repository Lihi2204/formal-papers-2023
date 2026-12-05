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

public import PaperLib.InformationTheory.QuantumCode.PauliStabilizer
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The 3D Chamon Stabilizer Model (`Section 2`)

This module formalizes Section 2 of Zhao, Wu, and Guo (`arXiv:2303.05267v1`), constructing the
3D Chamon stabilizer code on the periodic lattice
$\mathcal{A} = \mathbb{Z}_{2\alpha_x} \times \mathbb{Z}_{2\alpha_y} \times \mathbb{Z}_{2\alpha_z}$
directly over the canonical Pauli stabilizer carrier
`PaperLib.InformationTheory.QuantumCode.PauliStabilizer`.

## Main definitions and results
- `ChamonSite`, `siteParity`, `ChamonData`, `ChamonStabSite`: the lattice $\mathcal{A}$, data
  qubit sublattice $\mathcal{D}$ of cardinality $4\alpha_x\alpha_y\alpha_z$, and stabilizer
  sublattice $\mathcal{A} \setminus \mathcal{D}$ (Definition 1, `main.tex:224–232`).
- `chamonStabGen`, `chamonStabilizer`: the six-body stabilizer generators
  $S_s = X_{s+e_x^+} X_{s+e_x^-} Y_{s+e_y^+} Y_{s+e_y^-} Z_{s+e_z^+} Z_{s+e_z^-}$ and stabilizer
  subgroup $\mathcal{S}_{\mathcal{D}}$.
- `chamonStabGen_alphaY_eq_one`: Remark 1 (`main.tex:235–241`), degeneration to four-body $XZZX$
  stabilizers when $\alpha_y = 1$.
- `chamonStabGen_comm`: pairwise commutativity of all Chamon stabilizers (`main.tex:250–252`).
- `isStabilizerSubgroup_chamonStabilizer`: full `QuantumCode.IsStabilizerSubgroup` verification,
  including $-I \notin \mathcal{S}_{\mathcal{D}}$ for all $\alpha_x, \alpha_y, \alpha_z \ge 1$.
- `chamonEigenspace`: common eigenspace $\mathcal{E}_r$ for syndrome vector $r$
  (`main.tex:255-266`).
- `chamonStabSpace` and symplectic bridge lemmas relating membership in
  `Z(pauliGroup) ⊔ chamonStabilizer` and `N(chamonStabilizer)` to $\mathbb{F}_2$-linear algebra.
-/

namespace Papers.arxiv_2303_05267

open _root_.Matrix QuantumCode

public section

/-! ### Lattice geometry, data qubits, and stabilizer sites -/

/-- The 3D periodic lattice $\mathcal{A} = \mathbb{Z}_{2\alpha_x} \times \mathbb{Z}_{2\alpha_y}
\times \mathbb{Z}_{2\alpha_z}$ of the Chamon model (Definition 1, `main.tex:224–225`). -/
abbrev ChamonSite (αx αy αz : ℕ) : Type :=
  ZMod (2 * αx) × ZMod (2 * αy) × ZMod (2 * αz)

/-- Parity homomorphism $(x, y, z) \mapsto (x + y + z) \bmod 2$ on $\mathcal{A}$. -/
def siteParity {αx αy αz : ℕ} : ChamonSite αx αy αz →+ ZMod 2 where
  toFun p :=
    ZMod.castHom (dvd_mul_right 2 αx) (ZMod 2) p.1 +
    ZMod.castHom (dvd_mul_right 2 αy) (ZMod 2) p.2.1 +
    ZMod.castHom (dvd_mul_right 2 αz) (ZMod 2) p.2.2
  map_zero' := by simp
  map_add' a b := by simp; ring

@[simp] theorem siteParity_mk {αx αy αz : ℕ}
    (x : ZMod (2 * αx)) (y : ZMod (2 * αy)) (z : ZMod (2 * αz)) :
    siteParity (x, y, z) =
      ZMod.castHom (dvd_mul_right 2 αx) (ZMod 2) x +
      ZMod.castHom (dvd_mul_right 2 αy) (ZMod 2) y +
      ZMod.castHom (dvd_mul_right 2 αz) (ZMod 2) z := by rfl

/-- The data qubit sublattice
$\mathcal{D} = \{(x,y,z) \in \mathcal{A} \mid x+y+z \equiv 0 \pmod 2\}$. -/
abbrev ChamonData (αx αy αz : ℕ) : Type :=
  {p : ChamonSite αx αy αz // siteParity p = 0}

/-- The stabilizer site sublattice $\mathcal{A} \setminus \mathcal{D} =
\{(x,y,z) \in \mathcal{A} \mid x+y+z \equiv 1 \pmod 2\}$. -/
abbrev ChamonStabSite (αx αy αz : ℕ) : Type :=
  {s : ChamonSite αx αy αz // siteParity s = 1}

/-- Positive unit step $e_x^+ = (1, 0, 0)$ in $\mathcal{A}$. -/
def exPlus {αx αy αz : ℕ} : ChamonSite αx αy αz := (1, 0, 0)
/-- Negative unit step $e_x^- = (-1, 0, 0)$ in $\mathcal{A}$. -/
def exMinus {αx αy αz : ℕ} : ChamonSite αx αy αz := (-1, 0, 0)
/-- Positive unit step $e_y^+ = (0, 1, 0)$ in $\mathcal{A}$. -/
def eyPlus {αx αy αz : ℕ} : ChamonSite αx αy αz := (0, 1, 0)
/-- Negative unit step $e_y^- = (0, -1, 0)$ in $\mathcal{A}$. -/
def eyMinus {αx αy αz : ℕ} : ChamonSite αx αy αz := (0, -1, 0)
/-- Positive unit step $e_z^+ = (0, 0, 1)$ in $\mathcal{A}$. -/
def ezPlus {αx αy αz : ℕ} : ChamonSite αx αy αz := (0, 0, 1)
/-- Negative unit step $e_z^- = (0, 0, -1)$ in $\mathcal{A}$. -/
def ezMinus {αx αy αz : ℕ} : ChamonSite αx αy αz := (0, 0, -1)

theorem exPlus_def {αx αy αz : ℕ} : (exPlus : ChamonSite αx αy αz) = (1, 0, 0) := by rfl
theorem exMinus_def {αx αy αz : ℕ} : (exMinus : ChamonSite αx αy αz) = (-1, 0, 0) := by rfl
theorem eyPlus_def {αx αy αz : ℕ} : (eyPlus : ChamonSite αx αy αz) = (0, 1, 0) := by rfl
theorem eyMinus_def {αx αy αz : ℕ} : (eyMinus : ChamonSite αx αy αz) = (0, -1, 0) := by rfl
theorem ezPlus_def {αx αy αz : ℕ} : (ezPlus : ChamonSite αx αy αz) = (0, 0, 1) := by rfl
theorem ezMinus_def {αx αy αz : ℕ} : (ezMinus : ChamonSite αx αy αz) = (0, 0, -1) := by rfl

@[simp] theorem siteParity_exPlus {αx αy αz : ℕ} :
    siteParity (exPlus : ChamonSite αx αy αz) = 1 := by simp [exPlus]
@[simp] theorem siteParity_exMinus {αx αy αz : ℕ} :
    siteParity (exMinus : ChamonSite αx αy αz) = 1 := by simp [exMinus]
@[simp] theorem siteParity_eyPlus {αx αy αz : ℕ} :
    siteParity (eyPlus : ChamonSite αx αy αz) = 1 := by simp [eyPlus]
@[simp] theorem siteParity_eyMinus {αx αy αz : ℕ} :
    siteParity (eyMinus : ChamonSite αx αy αz) = 1 := by simp [eyMinus]
@[simp] theorem siteParity_ezPlus {αx αy αz : ℕ} :
    siteParity (ezPlus : ChamonSite αx αy αz) = 1 := by simp [ezPlus]
@[simp] theorem siteParity_ezMinus {αx αy αz : ℕ} :
    siteParity (ezMinus : ChamonSite αx αy αz) = 1 := by simp [ezMinus]

/-- Bijection $\mathcal{D} \simeq \mathcal{A} \setminus \mathcal{D}$ via $d \mapsto d + e_x^+$
(`main.tex:234`). -/
def dataEquivStabSite (αx αy αz : ℕ) : ChamonData αx αy αz ≃ ChamonStabSite αx αy αz where
  toFun d := ⟨d.1 + exPlus, by rw [map_add, d.2, siteParity_exPlus, zero_add]⟩
  invFun s := ⟨s.1 + exMinus, by
    rw [map_add, s.2, siteParity_exMinus]; decide⟩
  left_inv d := by
    ext <;> simp [exPlus, exMinus]
  right_inv s := by
    ext <;> simp [exPlus, exMinus]

/-- The parity complement equivalence $\mathcal{D} \oplus (\mathcal{A} \setminus \mathcal{D})
\simeq \mathcal{A}$. -/
def dataSumStabEquivSite (αx αy αz : ℕ) :
    ChamonData αx αy αz ⊕ ChamonStabSite αx αy αz ≃ ChamonSite αx αy αz where
  toFun
    | Sum.inl d => d.1
    | Sum.inr s => s.1
  invFun p :=
    if h : siteParity p = 0 then Sum.inl ⟨p, h⟩
    else Sum.inr ⟨p, by
      generalize siteParity p = b at h ⊢
      fin_cases b
      · exact (h rfl).elim
      · rfl⟩
  left_inv
    | Sum.inl ⟨p, hp⟩ => by simp [hp]
    | Sum.inr ⟨s, hs⟩ => by simp [hs]
  right_inv p := by
    by_cases h : siteParity p = 0 <;> simp [h]

/-- Cardinality of the data qubit set: $|\mathcal{D}| = 4 \alpha_x \alpha_y \alpha_z$
(`main.tex:258`). -/
theorem card_chamonData (αx αy αz : ℕ) [NeZero αx] [NeZero αy] [NeZero αz] :
    Fintype.card (ChamonData αx αy αz) = 4 * αx * αy * αz := by
  have hsum : Fintype.card (ChamonData αx αy αz) + Fintype.card (ChamonStabSite αx αy αz) =
      Fintype.card (ChamonSite αx αy αz) := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (dataSumStabEquivSite αx αy αz)
  have heq : Fintype.card (ChamonData αx αy αz) = Fintype.card (ChamonStabSite αx αy αz) :=
    Fintype.card_congr (dataEquivStabSite αx αy αz)
  have hsite : Fintype.card (ChamonSite αx αy αz) = 2 * (4 * αx * αy * αz) := by
    simp only [ChamonSite, Fintype.card_prod, ZMod.card]
    ring
  omega

/-- Cardinality of the stabilizer site set: $|\mathcal{A} \setminus \mathcal{D}| =
4 \alpha_x \alpha_y \alpha_z$. -/
theorem card_chamonStabSite (αx αy αz : ℕ) [NeZero αx] [NeZero αy] [NeZero αz] :
    Fintype.card (ChamonStabSite αx αy αz) = 4 * αx * αy * αz := by
  rw [← Fintype.card_congr (dataEquivStabSite αx αy αz), card_chamonData]

/-! ### Hermitian Pauli group elements from symplectic vectors -/

section PauliHermAPI

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Hermitian Pauli unitary `pauliHermOp a b` as an element of `Matrix.pauliGroup ι`. -/
noncomputable def pauliHermUnitary (a b : ι → ZMod 2) : Matrix.pauliGroup ι :=
  ⟨⟨Matrix.pauliHermOp a b, by
      rw [Matrix.mem_unitaryGroup_iff']
      have hH : (Matrix.pauliHermOp a b)ᴴ = Matrix.pauliHermOp a b := by
        rw [Matrix.pauliHermOp_eq_smul_pauliOp, conjTranspose_smul, Matrix.pauliOp_conjTranspose,
          smul_smul]
        congr 1
        set k : ℕ := ∑ i : ι, (a i * b i).val
        have hdot : (a ⬝ᵥ b).val = k % 2 := by
          simp only [dotProduct, k]
          have hcast : ((∑ i : ι, (a i * b i).val : ℕ) : ZMod 2) = ∑ i : ι, a i * b i := by
            push_cast; simp
          rw [← hcast, ZMod.val_natCast]
        rw [hdot, show (-1 : ℂ) ^ (k % 2) = (-1 : ℂ) ^ k by
          conv_rhs => rw [← Nat.mod_add_div k 2, pow_add, pow_mul]; simp]
        rw [star_pow, Complex.star_def, Complex.conj_I, ← mul_pow]
        have : (-Complex.I) * (-1 : ℂ) = Complex.I := by ring
        rw [this]
      rw [star_eq_conjTranspose, hH, Matrix.pauliHermOp_mul_self]⟩,
    by
      rw [Matrix.mem_pauliGroup_iff]
      set k : ℕ := ∑ i : ι, (a i * b i).val
      refine ⟨(k : ZMod 4), a, b, ?_⟩
      change Matrix.pauliHermOp a b = (Complex.I ^ (k : ZMod 4).val) • Matrix.pauliOp a b
      rw [Matrix.pauliHermOp_eq_smul_pauliOp, ZMod.val_natCast]
      congr 1
      change (Complex.I : ℂ) ^ k = (Complex.I : ℂ) ^ (k % 4)
      have hp4 : (Complex.I : ℂ) ^ 4 = 1 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num
      conv_lhs => rw [← Nat.mod_add_div k 4, pow_add, pow_mul, hp4, one_pow, mul_one]⟩

@[simp] theorem pauliHermUnitary_coe (a b : ι → ZMod 2) :
    (pauliHermUnitary a b).1.1 = Matrix.pauliHermOp a b := by rfl

@[simp] theorem pauliSymplecticRepr_pauliHermUnitary (a b : ι → ZMod 2) :
    Matrix.pauliSymplecticRepr (pauliHermUnitary a b) = (a, b) := by
  rw [Matrix.pauliSymplecticRepr_eq_iff]
  set k : ℕ := ∑ i : ι, (a i * b i).val
  refine ⟨(k : ZMod 4), ?_⟩
  change Matrix.pauliHermOp a b = (Complex.I ^ (k : ZMod 4).val) • Matrix.pauliOp a b
  rw [Matrix.pauliHermOp_eq_smul_pauliOp, ZMod.val_natCast]
  congr 1
  change (Complex.I : ℂ) ^ k = (Complex.I : ℂ) ^ (k % 4)
  have hp4 : (Complex.I : ℂ) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num
  conv_lhs => rw [← Nat.mod_add_div k 4, pow_add, pow_mul, hp4, one_pow, mul_one]

@[simp] theorem pauliHermUnitary_mul_self (a b : ι → ZMod 2) :
    pauliHermUnitary a b * pauliHermUnitary a b = 1 := by
  apply Subtype.ext; apply Subtype.ext
  exact Matrix.pauliHermOp_mul_self a b

@[simp] theorem pauliHermUnitary_sq (a b : ι → ZMod 2) :
    (pauliHermUnitary a b) ^ 2 = 1 := by
  rw [sq, pauliHermUnitary_mul_self]

@[simp] theorem pauliWeight_pauliHermUnitary (a b : ι → ZMod 2) :
    pauliWeight (pauliHermUnitary a b) = pauliSymplecticWeight a b := by
  rw [pauliWeight_def, pauliSymplecticRepr_pauliHermUnitary]

theorem pauliHermUnitary_comm_iff (a b a' b' : ι → ZMod 2) :
    Commute (pauliHermUnitary a b) (pauliHermUnitary a' b') ↔
      symplecticPairing a b a' b' = 0 := by
  rw [Matrix.mem_pauliGroup_comm_iff, pauliSymplecticRepr_pauliHermUnitary,
    pauliSymplecticRepr_pauliHermUnitary]

theorem pauliHermUnitary_mul_comm (a b a' b' : ι → ZMod 2) :
    (pauliHermUnitary a b).1.1 * (pauliHermUnitary a' b').1.1 =
      (-1 : ℂ) ^ (symplecticPairing a b a' b').val •
        ((pauliHermUnitary a' b').1.1 * (pauliHermUnitary a b).1.1) := by
  simpa only [pauliSymplecticRepr_pauliHermUnitary] using
    Matrix.pauliGroup_mul_comm (pauliHermUnitary a b) (pauliHermUnitary a' b')

/-- Pure-$X$ Hermitian Pauli operator supported on indicator vector `a`. -/
noncomputable def pauliXUnitary (a : ι → ZMod 2) : Matrix.pauliGroup ι :=
  pauliHermUnitary a 0

/-- Pure-$Z$ Hermitian Pauli operator supported on indicator vector `b`. -/
noncomputable def pauliZUnitary (b : ι → ZMod 2) : Matrix.pauliGroup ι :=
  pauliHermUnitary 0 b

/-- Pure-$Y$ Hermitian Pauli operator supported on indicator vector `c`. -/
noncomputable def pauliYUnitary (c : ι → ZMod 2) : Matrix.pauliGroup ι :=
  pauliHermUnitary c c

theorem pauliXUnitary_def (a : ι → ZMod 2) : pauliXUnitary a = pauliHermUnitary a 0 := by rfl
theorem pauliZUnitary_def (b : ι → ZMod 2) : pauliZUnitary b = pauliHermUnitary 0 b := by rfl
theorem pauliYUnitary_def (c : ι → ZMod 2) : pauliYUnitary c = pauliHermUnitary c c := by rfl

@[simp] theorem pauliXUnitary_mul (a₁ a₂ : ι → ZMod 2) :
    pauliXUnitary a₁ * pauliXUnitary a₂ = pauliXUnitary (a₁ + a₂) := by
  apply Subtype.ext; apply Subtype.ext
  change Matrix.pauliHermOp a₁ 0 * Matrix.pauliHermOp a₂ 0 = Matrix.pauliHermOp (a₁ + a₂) 0
  simp only [Matrix.pauliHermOp_eq_smul_pauliOp, Pi.zero_apply, mul_zero, ZMod.val_zero,
    Finset.sum_const_zero, pow_zero, one_smul, Matrix.pauliOp_mul, zero_dotProduct,
    add_zero]

@[simp] theorem pauliZUnitary_mul (b₁ b₂ : ι → ZMod 2) :
    pauliZUnitary b₁ * pauliZUnitary b₂ = pauliZUnitary (b₁ + b₂) := by
  apply Subtype.ext; apply Subtype.ext
  change Matrix.pauliHermOp 0 b₁ * Matrix.pauliHermOp 0 b₂ = Matrix.pauliHermOp 0 (b₁ + b₂)
  simp only [Matrix.pauliHermOp_eq_smul_pauliOp, Pi.zero_apply, zero_mul, ZMod.val_zero,
    Finset.sum_const_zero, pow_zero, one_smul, Matrix.pauliOp_mul, dotProduct_zero,
    add_zero]

@[simp] theorem pauliXUnitary_zero : pauliXUnitary (0 : ι → ZMod 2) = 1 := by
  apply Subtype.ext; apply Subtype.ext
  change Matrix.pauliHermOp 0 0 = 1
  simp [Matrix.pauliHermOp_eq_smul_pauliOp, Matrix.pauliOp_zero_zero]

@[simp] theorem pauliZUnitary_zero : pauliZUnitary (0 : ι → ZMod 2) = 1 := by
  apply Subtype.ext; apply Subtype.ext
  change Matrix.pauliHermOp 0 0 = 1
  simp [Matrix.pauliHermOp_eq_smul_pauliOp, Matrix.pauliOp_zero_zero]

theorem pauliXUnitary_list_prod {κ : Type*} (L : List κ) (f : κ → ι → ZMod 2) :
    (L.map (fun k => pauliXUnitary (f k))).prod = pauliXUnitary (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a tl ih => simp [ih]

theorem pauliZUnitary_list_prod {κ : Type*} (L : List κ) (f : κ → ι → ZMod 2) :
    (L.map (fun k => pauliZUnitary (f k))).prod = pauliZUnitary (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a tl ih => simp [ih]

end PauliHermAPI

/-! ### Chamon stabilizer generators, Remark 1, and commutativity -/

/-- Indicator vector on $\mathcal{D}$ at lattice point `p ∈ A` (equals $1$ iff $d = p$). -/
def siteInd {αx αy αz : ℕ} (p : ChamonSite αx αy αz) (d : ChamonData αx αy αz) : ZMod 2 :=
  if d.1 = p then 1 else 0

@[simp] theorem siteInd_apply {αx αy αz : ℕ}
    (p : ChamonSite αx αy αz) (d : ChamonData αx αy αz) :
    siteInd p d = if d.1 = p then 1 else 0 := by rfl

@[simp] theorem siteInd_dotProduct {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (p : ChamonSite αx αy αz) (hp : siteParity p = 0) (v : ChamonData αx αy αz → ZMod 2) :
    siteInd p ⬝ᵥ v = v ⟨p, hp⟩ := by
  simp only [dotProduct, siteInd]
  rw [Finset.sum_eq_single ⟨p, hp⟩]
  · simp
  · intro d _ hne
    have : d.1 ≠ p := fun h => hne (Subtype.ext h)
    simp [this]
  · intro h; exact (h (Finset.mem_univ _)).elim

@[simp] theorem dotProduct_siteInd {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (v : ChamonData αx αy αz → ZMod 2) (p : ChamonSite αx αy αz) (hp : siteParity p = 0) :
    v ⬝ᵥ siteInd p = v ⟨p, hp⟩ := by
  rw [dotProduct_comm, siteInd_dotProduct]

/-- Symplectic $X$-component of the Chamon stabilizer generator $S_s$:
acts as $X$ on $s \pm e_x$ and as $Y$ (hence also $X$-bit $1$) on $s \pm e_y$. -/
def stabXVec {αx αy αz : ℕ} (s : ChamonStabSite αx αy αz) : ChamonData αx αy αz → ZMod 2 :=
  fun d =>
    siteInd (s.1 + exPlus) d + siteInd (s.1 + exMinus) d +
    siteInd (s.1 + eyPlus) d + siteInd (s.1 + eyMinus) d

/-- Symplectic $Z$-component of the Chamon stabilizer generator $S_s$:
acts as $Y$ (hence $Z$-bit $1$) on $s \pm e_y$ and as $Z$ on $s \pm e_z$. -/
def stabZVec {αx αy αz : ℕ} (s : ChamonStabSite αx αy αz) : ChamonData αx αy αz → ZMod 2 :=
  fun d =>
    siteInd (s.1 + eyPlus) d + siteInd (s.1 + eyMinus) d +
    siteInd (s.1 + ezPlus) d + siteInd (s.1 + ezMinus) d

theorem stabXVec_apply {αx αy αz : ℕ} (s : ChamonStabSite αx αy αz) (d : ChamonData αx αy αz) :
    stabXVec s d =
      siteInd (s.1 + exPlus) d + siteInd (s.1 + exMinus) d +
      siteInd (s.1 + eyPlus) d + siteInd (s.1 + eyMinus) d := by rfl

theorem stabZVec_apply {αx αy αz : ℕ} (s : ChamonStabSite αx αy αz) (d : ChamonData αx αy αz) :
    stabZVec s d =
      siteInd (s.1 + eyPlus) d + siteInd (s.1 + eyMinus) d +
      siteInd (s.1 + ezPlus) d + siteInd (s.1 + ezMinus) d := by rfl

/-- The six-body Chamon stabilizer generator $S_s = X_{s+e_x^+} X_{s+e_x^-} Y_{s+e_y^+}
Y_{s+e_y^-} Z_{s+e_z^+} Z_{s+e_z^-}$ in `Matrix.pauliGroup (ChamonData αx αy αz)`
(Definition 1, Eq. (1), `main.tex:228`). -/
noncomputable def chamonStabGenPauli {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (s : ChamonStabSite αx αy αz) : Matrix.pauliGroup (ChamonData αx αy αz) :=
  pauliHermUnitary (stabXVec s) (stabZVec s)

theorem chamonStabGenPauli_def {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (s : ChamonStabSite αx αy αz) :
    chamonStabGenPauli s = pauliHermUnitary (stabXVec s) (stabZVec s) := by rfl

/-- The stabilizer generator $S_s$ in `Matrix.unitaryGroup (ChamonData αx αy αz → ZMod 2) ℂ`. -/
noncomputable def chamonStabGen {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (s : ChamonStabSite αx αy αz) :
    Matrix.unitaryGroup (ChamonData αx αy αz → ZMod 2) ℂ :=
  (chamonStabGenPauli s).1

theorem chamonStabGen_def {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (s : ChamonStabSite αx αy αz) :
    chamonStabGen s = (chamonStabGenPauli s).1 := by rfl

/-- The Chamon stabilizer subgroup $\mathcal{S}_{\mathcal{D}} = \langle S_s \mid s \in
\mathcal{A} \setminus \mathcal{D} \rangle$ (Definition 1, `main.tex:230`). -/
noncomputable def chamonStabilizer (αx αy αz : ℕ) [NeZero αx] [NeZero αy] [NeZero αz] :
    Subgroup (Matrix.unitaryGroup (ChamonData αx αy αz → ZMod 2) ℂ) :=
  Subgroup.closure (Set.range (chamonStabGen (αx := αx) (αy := αy) (αz := αz)))

theorem chamonStabilizer_def (αx αy αz : ℕ) [NeZero αx] [NeZero αy] [NeZero αz] :
    chamonStabilizer αx αy αz =
      Subgroup.closure (Set.range (chamonStabGen (αx := αx) (αy := αy) (αz := αz))) := by rfl

theorem chamonStabGen_mem {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (s : ChamonStabSite αx αy αz) :
    chamonStabGen s ∈ chamonStabilizer αx αy αz :=
  Subgroup.subset_closure ⟨s, rfl⟩

/-- **Remark 1 (`main.tex:235–241`)**: when $\alpha_y = 1$, the two $Y$-neighbors $s + e_y^+$ and
$s + e_y^-$ coincide in $\mathbb{Z}_2$, so $Y_{e_y^+} Y_{e_y^-} = I$ and $S_s$ degenerates to the
four-body $XZZX$ stabilizer $X_{e_x^+} X_{e_x^-} Z_{e_z^+} Z_{e_z^-}$. -/
theorem chamonStabGen_alphaY_eq_one {αx αz : ℕ}
    (s : ChamonStabSite αx 1 αz) :
    stabXVec s = (fun d => siteInd (s.1 + exPlus) d + siteInd (s.1 + exMinus) d) ∧
    stabZVec s = (fun d => siteInd (s.1 + ezPlus) d + siteInd (s.1 + ezMinus) d) := by
  have hy : (eyPlus : ChamonSite αx 1 αz) = eyMinus := by
    ext
    · rfl
    · simp only [eyPlus, eyMinus]; decide
    · rfl
  constructor
  · funext d
    simp only [stabXVec, hy]
    have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
    rw [add_assoc, h2, add_zero]
  · funext d
    simp only [stabZVec, hy]
    have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
    rw [h2, zero_add]

/-- Adding an odd-parity step to a stabilizer site produces a data-qubit site. -/
theorem parity_add_step {αx αy αz : ℕ} (s : ChamonStabSite αx αy αz)
    (e : ChamonSite αx αy αz) (he : siteParity e = 1) :
    siteParity (s.1 + e) = 0 := by
  rw [map_add, s.2, he]; decide

/-- Exact dot-product formula `stabXVec s ⬝ᵥ v` for any `v : ChamonData → ZMod 2`. -/
theorem stabXVec_dotProduct {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (s : ChamonStabSite αx αy αz) (v : ChamonData αx αy αz → ZMod 2) :
    stabXVec s ⬝ᵥ v =
      v ⟨s.1 + exPlus, parity_add_step s exPlus siteParity_exPlus⟩ +
      v ⟨s.1 + exMinus, parity_add_step s exMinus siteParity_exMinus⟩ +
      v ⟨s.1 + eyPlus, parity_add_step s eyPlus siteParity_eyPlus⟩ +
      v ⟨s.1 + eyMinus, parity_add_step s eyMinus siteParity_eyMinus⟩ := by
  change (siteInd (s.1 + exPlus) + siteInd (s.1 + exMinus) +
    siteInd (s.1 + eyPlus) + siteInd (s.1 + eyMinus)) ⬝ᵥ v = _
  simp only [add_dotProduct]
  rw [siteInd_dotProduct _ (parity_add_step s exPlus siteParity_exPlus),
    siteInd_dotProduct _ (parity_add_step s exMinus siteParity_exMinus),
    siteInd_dotProduct _ (parity_add_step s eyPlus siteParity_eyPlus),
    siteInd_dotProduct _ (parity_add_step s eyMinus siteParity_eyMinus)]

/-- Exact dot-product formula `stabZVec s ⬝ᵥ v` for any `v : ChamonData → ZMod 2`. -/
theorem stabZVec_dotProduct {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (s : ChamonStabSite αx αy αz) (v : ChamonData αx αy αz → ZMod 2) :
    stabZVec s ⬝ᵥ v =
      v ⟨s.1 + eyPlus, parity_add_step s eyPlus siteParity_eyPlus⟩ +
      v ⟨s.1 + eyMinus, parity_add_step s eyMinus siteParity_eyMinus⟩ +
      v ⟨s.1 + ezPlus, parity_add_step s ezPlus siteParity_ezPlus⟩ +
      v ⟨s.1 + ezMinus, parity_add_step s ezMinus siteParity_ezMinus⟩ := by
  change (siteInd (s.1 + eyPlus) + siteInd (s.1 + eyMinus) +
    siteInd (s.1 + ezPlus) + siteInd (s.1 + ezMinus)) ⬝ᵥ v = _
  simp only [add_dotProduct]
  rw [siteInd_dotProduct _ (parity_add_step s eyPlus siteParity_eyPlus),
    siteInd_dotProduct _ (parity_add_step s eyMinus siteParity_eyMinus),
    siteInd_dotProduct _ (parity_add_step s ezPlus siteParity_ezPlus),
    siteInd_dotProduct _ (parity_add_step s ezMinus siteParity_ezMinus)]

/-- Exact symplectic pairing between a stabilizer generator $S_s$ and any Pauli `(a, b)`. -/
theorem symplecticPairing_stab {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (s : ChamonStabSite αx αy αz) (a b : ChamonData αx αy αz → ZMod 2) :
    symplecticPairing (stabXVec s) (stabZVec s) a b =
      (b ⟨s.1 + exPlus, parity_add_step s exPlus siteParity_exPlus⟩ +
       b ⟨s.1 + exMinus, parity_add_step s exMinus siteParity_exMinus⟩) +
      ((a ⟨s.1 + eyPlus, parity_add_step s eyPlus siteParity_eyPlus⟩ +
        b ⟨s.1 + eyPlus, parity_add_step s eyPlus siteParity_eyPlus⟩) +
       (a ⟨s.1 + eyMinus, parity_add_step s eyMinus siteParity_eyMinus⟩ +
        b ⟨s.1 + eyMinus, parity_add_step s eyMinus siteParity_eyMinus⟩)) +
      (a ⟨s.1 + ezPlus, parity_add_step s ezPlus siteParity_ezPlus⟩ +
       a ⟨s.1 + ezMinus, parity_add_step s ezMinus siteParity_ezMinus⟩) := by
  rw [symplecticPairing_def, stabXVec_dotProduct, stabZVec_dotProduct]
  ring

private lemma siteInd_shift_symm {αx αy αz : ℕ}
    (s s' : ChamonSite αx αy αz) (e₁ e₂ : ChamonSite αx αy αz) :
    (s + e₁ = s' + e₂) ↔ (s - e₂ = s' - e₁) := by
  constructor <;> intro h
  · calc s - e₂ = (s + e₁) - e₂ - e₁ := by abel
      _ = (s' + e₂) - e₂ - e₁ := by rw [h]
      _ = s' - e₁ := by abel
  · calc s + e₁ = (s - e₂) + e₂ + e₁ := by abel
      _ = (s' - e₁) + e₂ + e₁ := by rw [h]
      _ = s' + e₂ := by abel

private lemma ite_eq_iff_ite_eq {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (if P then (1 : ZMod 2) else 0) = (if Q then 1 else 0) := by
  by_cases hp : P
  · simp [hp, h.mp hp]
  · simp [hp, mt h.mpr hp]

/-- Symplectic pairing of any two Chamon stabilizer generators vanishes (`main.tex:250–252`). -/
theorem symplecticPairing_stab_stab {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (s s' : ChamonStabSite αx αy αz) :
    symplecticPairing (stabXVec s) (stabZVec s) (stabXVec s') (stabZVec s') = 0 := by
  rw [symplecticPairing_def, stabXVec_dotProduct, stabZVec_dotProduct]
  simp only [stabXVec, stabZVec, siteInd]
  have hx : (exMinus : ChamonSite αx αy αz) = -exPlus := by ext <;> simp [exMinus, exPlus]
  have hy : (eyMinus : ChamonSite αx αy αz) = -eyPlus := by ext <;> simp [eyMinus, eyPlus]
  have hz : (ezMinus : ChamonSite αx αy αz) = -ezPlus := by ext <;> simp [ezMinus, ezPlus]
  have swap : ∀ (e₁ e₂ : ChamonSite αx αy αz),
      (if s.1 + e₁ = s'.1 + e₂ then (1 : ZMod 2) else 0) =
      (if s.1 + (-e₂) = s'.1 + (-e₁) then 1 else 0) := by
    intro e₁ e₂
    exact ite_eq_iff_ite_eq (by
      simpa only [sub_eq_add_neg] using siteInd_shift_symm s.1 s'.1 e₁ e₂)
  simp only [hx, hy, hz]
  rw [swap exPlus eyPlus, swap exPlus (-eyPlus), swap (-exPlus) eyPlus, swap (-exPlus) (-eyPlus),
      swap exPlus ezPlus, swap exPlus (-ezPlus), swap (-exPlus) ezPlus, swap (-exPlus) (-ezPlus),
      swap eyPlus ezPlus, swap eyPlus (-ezPlus), swap (-eyPlus) ezPlus, swap (-eyPlus) (-ezPlus),
      swap eyPlus (-eyPlus), swap (-eyPlus) eyPlus]
  simp only [neg_neg]
  ring_nf
  have h2 : (2 : ZMod 2) = 0 := by decide
  simp [h2]

/-- All Chamon stabilizer generators commute pairwise (`main.tex:250–252`). -/
theorem chamonStabGen_comm {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (s s' : ChamonStabSite αx αy αz) :
    chamonStabGen s * chamonStabGen s' = chamonStabGen s' * chamonStabGen s := by
  have hc : Commute (chamonStabGenPauli s) (chamonStabGenPauli s') :=
    (pauliHermUnitary_comm_iff _ _ _ _).mpr (symplecticPairing_stab_stab s s')
  exact congrArg Subtype.val hc.eq

/-! ### Proof that `-I ∉ chamonStabilizer` and `IsStabilizerSubgroup` -/

private def natDot {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (u v : ChamonData αx αy αz → ZMod 2) : ℕ :=
  ∑ d : ChamonData αx αy αz, (u d).val * (v d).val

private lemma natDot_mod_two {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (u v : ChamonData αx αy αz → ZMod 2) :
    (natDot u v : ZMod 2) = u ⬝ᵥ v := by
  simp only [natDot, dotProduct, Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val]

private lemma stabZ_natDot_stabX_symm {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (s s' : ChamonStabSite αx αy αz) :
    natDot (stabZVec s) (stabXVec s') = natDot (stabZVec s') (stabXVec s) := by
  have hinv_par : ∀ d : ChamonData αx αy αz, siteParity (s.1 + s'.1 - d.1) = 0 := by
    intro d; rw [map_sub, map_add, s.2, s'.2, d.2]; decide
  let φ : ChamonData αx αy αz → ChamonData αx αy αz :=
    fun d => ⟨s.1 + s'.1 - d.1, hinv_par d⟩
  have hφ_inv : Function.Involutive φ := fun d => by ext <;> simp [φ]
  have hiff : ∀ (d : ChamonData αx αy αz) (e : ChamonSite αx αy αz),
      (s.1 + s'.1 - d.1 = s'.1 + e) ↔ (d.1 = s.1 + (-e)) := fun d e => by
    constructor <;> intro h
    · calc d.1 = (s.1 + s'.1) - (s.1 + s'.1 - d.1) := by abel
        _ = (s.1 + s'.1) - (s'.1 + e) := by rw [h]
        _ = s.1 + (-e) := by abel
    · rw [h]; abel
  have hiff' : ∀ (d : ChamonData αx αy αz) (e : ChamonSite αx αy αz),
      (s.1 + s'.1 - d.1 = s.1 + e) ↔ (d.1 = s'.1 + (-e)) := fun d e => by
    constructor <;> intro h
    · calc d.1 = (s.1 + s'.1) - (s.1 + s'.1 - d.1) := by abel
        _ = (s.1 + s'.1) - (s.1 + e) := by rw [h]
        _ = s'.1 + (-e) := by abel
    · rw [h]; abel
  have hx : (exMinus : ChamonSite αx αy αz) = -exPlus := by ext <;> simp [exMinus, exPlus]
  have hy : (eyMinus : ChamonSite αx αy αz) = -eyPlus := by ext <;> simp [eyMinus, eyPlus]
  have hz : (ezMinus : ChamonSite αx αy αz) = -ezPlus := by ext <;> simp [ezMinus, ezPlus]
  have hswapX : ∀ d, stabXVec s' (φ d) = stabXVec s d := fun d => by
    simp only [stabXVec, siteInd, φ, hx, hy]
    rw [ite_eq_iff_ite_eq (hiff d exPlus), ite_eq_iff_ite_eq (hiff d (-exPlus)),
      ite_eq_iff_ite_eq (hiff d eyPlus), ite_eq_iff_ite_eq (hiff d (-eyPlus))]
    simp only [neg_neg]; ring
  have hswapZ : ∀ d, stabZVec s (φ d) = stabZVec s' d := fun d => by
    simp only [stabZVec, siteInd, φ, hy, hz]
    rw [ite_eq_iff_ite_eq (hiff' d eyPlus), ite_eq_iff_ite_eq (hiff' d (-eyPlus)),
      ite_eq_iff_ite_eq (hiff' d ezPlus), ite_eq_iff_ite_eq (hiff' d (-ezPlus))]
    simp only [neg_neg]; ring
  unfold natDot
  rw [← Equiv.sum_comp hφ_inv.toPerm]
  refine Finset.sum_congr rfl fun d _ => ?_
  change (stabZVec s (φ d)).val * (stabXVec s' (φ d)).val = _
  rw [hswapZ d, hswapX d]

private lemma stabZ_natDot_stabX_self {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (s : ChamonStabSite αx αy αz) :
    natDot (stabZVec s) (stabXVec s) =
      ∑ d : ChamonData αx αy αz, (stabXVec s d * stabZVec s d).val := by
  unfold natDot
  refine Finset.sum_congr rfl fun d _ => ?_
  generalize stabZVec s d = z; generalize stabXVec s d = x
  revert x z; decide

private lemma coe_prod_chamonStabGenPauli {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (L : List (ChamonStabSite αx αy αz)) :
    (L.map chamonStabGenPauli).prod.1 = (L.map chamonStabGen).prod := by
  induction L with
  | nil => rfl
  | cons s tl ih =>
    simp only [List.map_cons, List.prod_cons, Subgroup.coe_mul, ih, chamonStabGen]

private lemma pauliSymplecticRepr_prod_chamonStabGenPauli {αx αy αz : ℕ}
    [NeZero αx] [NeZero αy] [NeZero αz] (L : List (ChamonStabSite αx αy αz)) :
    Matrix.pauliSymplecticRepr (L.map chamonStabGenPauli).prod =
      ((L.map stabXVec).sum, (L.map stabZVec).sum) := by
  induction L with
  | nil => simp [Matrix.pauliSymplecticRepr_one]
  | cons s tl ih =>
    rw [List.map_cons, List.prod_cons, Matrix.pauliSymplecticRepr_mul, ih,
      chamonStabGenPauli, pauliSymplecticRepr_pauliHermUnitary]
    simp

private lemma list_sum_map_add {α : Type*} (L : List α) (f g : α → ℕ) :
    (L.map fun x => f x + g x).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a tl ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private lemma list_sum_map_toList {α β : Type*} [AddCommMonoid β] (R : Finset α) (f : α → β) :
    (R.toList.map f).sum = ∑ s ∈ R, f s := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

private lemma prod_chamonStabGen_eq_one_of_sum_zero {αx αy αz : ℕ}
    [NeZero αx] [NeZero αy] [NeZero αz]
    (R : Finset (ChamonStabSite αx αy αz))
    (hX : ∑ s ∈ R, stabXVec s = 0) (hZ : ∑ s ∈ R, stabZVec s = 0) :
    (R.toList.map chamonStabGenPauli).prod = 1 := by
  have hlist : ∀ (L : List (ChamonStabSite αx αy αz)),
      ∃ (e : ℕ),
        (L.map chamonStabGenPauli).prod.1.1 =
          Complex.I ^ e •
            Matrix.pauliOp (L.map stabXVec).sum (L.map stabZVec).sum ∧
        e % 4 =
          ((L.map (fun s => ∑ d : ChamonData αx αy αz, (stabXVec s d * stabZVec s d).val)).sum +
            2 * (L.tails.map fun t => match t with
              | [] => 0
              | s :: rest => (rest.map (fun s' => natDot (stabZVec s) (stabXVec s'))).sum).sum)
            % 4 := by
    intro L
    induction L with
    | nil =>
      refine ⟨0, ?_, by simp⟩
      simp [Matrix.pauliOp_zero_zero]
    | cons s rest ih =>
      obtain ⟨e, hmat, he⟩ := ih
      set ks := ∑ d : ChamonData αx αy αz, (stabXVec s d * stabZVec s d).val
      set dot_val := (stabZVec s ⬝ᵥ (rest.map stabXVec).sum).val
      refine ⟨ks + 2 * dot_val + e, ?_, ?_⟩
      · simp only [List.map_cons, List.prod_cons, List.sum_cons]
        change (chamonStabGenPauli s).1.1 * (rest.map chamonStabGenPauli).prod.1.1 = _
        rw [chamonStabGenPauli, hmat, pauliHermUnitary_coe, Matrix.pauliHermOp_eq_smul_pauliOp,
          smul_mul_smul_comm, Matrix.pauliOp_mul, smul_smul]
        congr 1
        rw [pow_add, pow_add, pow_mul, Complex.I_sq]
        ring
      · have hdot_mod : dot_val % 2 =
            ((rest.map (fun s' => natDot (stabZVec s) (stabXVec s'))).sum) % 2 := by
          have hcast : ((dot_val : ℕ) : ZMod 2) =
              (((rest.map (fun s' => natDot (stabZVec s) (stabXVec s'))).sum : ℕ) : ZMod 2) := by
            simp only [dot_val, ZMod.natCast_zmod_val]
            clear hmat he e
            induction rest with
            | nil => simp
            | cons s' tl ih' =>
              simp only [List.map_cons, List.sum_cons, dotProduct_add, Nat.cast_add,
                natDot_mod_two, ih']
          have hval := congrArg ZMod.val hcast
          rw [ZMod.val_natCast, ZMod.val_natCast] at hval
          exact hval
        have h2dot : (2 * dot_val) % 4 =
            (2 * (rest.map (fun s' => natDot (stabZVec s) (stabXVec s'))).sum) % 4 := by
          omega
        simp only [List.map_cons, List.sum_cons, List.tails]
        have hstep : (ks + 2 * dot_val + e) % 4 =
            (ks + (2 * dot_val) % 4 + e % 4) % 4 := by omega
        rw [hstep, h2dot, he]
        omega
  obtain ⟨e, hmat, he⟩ := hlist R.toList
  have hsumX : (R.toList.map stabXVec).sum = 0 := by
    rw [list_sum_map_toList]; exact hX
  have hsumZ : (R.toList.map stabZVec).sum = 0 := by
    rw [list_sum_map_toList]; exact hZ
  have hdouble :
      ∀ (L : List (ChamonStabSite αx αy αz)),
        (L.map fun s => (L.map fun s' => natDot (stabZVec s) (stabXVec s')).sum).sum =
        (L.map fun s => natDot (stabZVec s) (stabXVec s)).sum +
        2 * (L.tails.map fun t => match t with
          | [] => 0
          | s :: rest => (rest.map fun s' => natDot (stabZVec s) (stabXVec s')).sum).sum := by
    intro L
    induction L with
    | nil => simp
    | cons s rest ih =>
      simp only [List.map_cons, List.sum_cons, List.tails]
      have hsym : (rest.map fun s' => natDot (stabZVec s') (stabXVec s)).sum =
          (rest.map fun s' => natDot (stabZVec s) (stabXVec s')).sum := by
        congr 1; apply List.map_congr_left
        intro s' _; exact stabZ_natDot_stabX_symm s' s
      rw [list_sum_map_add rest (fun x => natDot (stabZVec x) (stabXVec s))
        (fun x => (rest.map fun s' => natDot (stabZVec x) (stabXVec s')).sum), hsym, ih]
      omega
  have hdiag : (R.toList.map (fun s => ∑ d : ChamonData αx αy αz,
      (stabXVec s d * stabZVec s d).val)).sum =
      (R.toList.map fun s => natDot (stabZVec s) (stabXVec s)).sum := by
    congr 1; apply List.map_congr_left
    intro s _; exact (stabZ_natDot_stabX_self s).symm
  have hdiv4 : 4 ∣ (R.toList.map fun s =>
      (R.toList.map fun s' => natDot (stabZVec s) (stabXVec s')).sum).sum := by
    have hrew : (R.toList.map fun s =>
        (R.toList.map fun s' => natDot (stabZVec s) (stabXVec s')).sum).sum =
        ∑ d : ChamonData αx αy αz,
          (∑ s ∈ R, (stabZVec s d).val) * (∑ s' ∈ R, (stabXVec s' d).val) := by
      simp_rw [list_sum_map_toList]
      simp only [natDot]
      trans (∑ s ∈ R, ∑ d : ChamonData αx αy αz,
          (stabZVec s d).val * ∑ s' ∈ R, (stabXVec s' d).val)
      · refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_mul]
    rw [hrew]
    refine Finset.dvd_sum fun d _ => ?_
    have hZe : 2 ∣ ∑ s ∈ R, (stabZVec s d).val := by
      have h0 : ((∑ s ∈ R, (stabZVec s d).val : ℕ) : ZMod 2) = 0 := by
        push_cast; simpa [ZMod.natCast_zmod_val] using congrFun hZ d
      exact (ZMod.natCast_eq_zero_iff _ 2).mp h0
    have hXe : 2 ∣ ∑ s' ∈ R, (stabXVec s' d).val := by
      have h0 : ((∑ s' ∈ R, (stabXVec s' d).val : ℕ) : ZMod 2) = 0 := by
        push_cast; simpa [ZMod.natCast_zmod_val] using congrFun hX d
      exact (ZMod.natCast_eq_zero_iff _ 2).mp h0
    obtain ⟨a, ha⟩ := hZe; obtain ⟨b, hb⟩ := hXe
    rw [ha, hb]; exact ⟨a * b, by ring⟩
  have he0 : e % 4 = 0 := by
    rw [he, hdiag, ← hdouble R.toList]
    exact Nat.mod_eq_zero_of_dvd hdiv4
  apply Subtype.ext; apply Subtype.ext
  rw [hmat, hsumX, hsumZ, Matrix.pauliOp_zero_zero]
  have hp4 : (Complex.I : ℂ) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num
  have hIe : (Complex.I : ℂ) ^ e = 1 := by
    rw [← Nat.mod_add_div e 4, he0, zero_add, pow_mul, hp4, one_pow]
  rw [hIe, one_smul]; rfl

/-- Every element of `chamonStabilizer` is a product over some finite subset `R` of generators. -/
theorem mem_chamonStabilizer_iff_exists_finset {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    {U : Matrix.unitaryGroup (ChamonData αx αy αz → ZMod 2) ℂ} :
    U ∈ chamonStabilizer αx αy αz ↔
      ∃ R : Finset (ChamonStabSite αx αy αz), U = (R.toList.map chamonStabGen).prod := by
  have hcomm_list : ∀ (s : ChamonStabSite αx αy αz) (L : List (ChamonStabSite αx αy αz)),
      chamonStabGen s * (L.map chamonStabGen).prod =
        (L.map chamonStabGen).prod * chamonStabGen s := by
    intro s L
    induction L with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [← mul_assoc, chamonStabGen_comm s a, mul_assoc, ih, ← mul_assoc]
  have hperm : ∀ {L₁ L₂ : List (ChamonStabSite αx αy αz)}, L₁.Perm L₂ →
      (L₁.map chamonStabGen).prod = (L₂.map chamonStabGen).prod := by
    intro L₁ L₂ h
    induction h with
    | nil => rfl
    | cons x _ ih => simp [ih]
    | swap x y l =>
      simp only [List.map_cons, List.prod_cons, ← mul_assoc, chamonStabGen_comm y x]
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  have hsq : ∀ s : ChamonStabSite αx αy αz, chamonStabGen s * chamonStabGen s = 1 := fun s =>
    congrArg Subtype.val (pauliHermUnitary_mul_self (stabXVec s) (stabZVec s))
  have hmul_finset : ∀ R₁ R₂ : Finset (ChamonStabSite αx αy αz),
      ∃ R : Finset (ChamonStabSite αx αy αz),
        (R₁.toList.map chamonStabGen).prod * (R₂.toList.map chamonStabGen).prod =
          (R.toList.map chamonStabGen).prod := by
    classical
    intro R₁ R₂
    induction R₁ using Finset.induction_on generalizing R₂ with
    | empty => exact ⟨R₂, by simp⟩
    | @insert s R₁ hs ih =>
      have hperm1 : (insert s R₁).toList.Perm (s :: R₁.toList) := Finset.toList_insert hs
      rw [hperm hperm1, List.map_cons, List.prod_cons, mul_assoc]
      obtain ⟨R₃, hR₃⟩ := ih R₂
      rw [hR₃]
      by_cases hs3 : s ∈ R₃
      · refine ⟨R₃.erase s, ?_⟩
        have hp3 : R₃.toList.Perm (s :: (R₃.erase s).toList) := by
          have := Finset.toList_insert (Finset.notMem_erase s R₃)
          rwa [Finset.insert_erase hs3] at this
        rw [hperm hp3, List.map_cons, List.prod_cons, ← mul_assoc, hsq s, one_mul]
      · refine ⟨insert s R₃, ?_⟩
        have hp3 : (insert s R₃).toList.Perm (s :: R₃.toList) := Finset.toList_insert hs3
        rw [hperm hp3, List.map_cons, List.prod_cons]
  constructor
  · intro hU
    refine Subgroup.closure_induction
      (p := fun V _ =>
        ∃ R : Finset (ChamonStabSite αx αy αz), V = (R.toList.map chamonStabGen).prod)
      ?_ ?_ ?_ ?_ hU
    · rintro _ ⟨s, rfl⟩; exact ⟨{s}, by simp⟩
    · exact ⟨∅, by simp⟩
    · rintro _ _ _ _ ⟨R₁, rfl⟩ ⟨R₂, rfl⟩; exact hmul_finset R₁ R₂
    · rintro _ _ ⟨R, rfl⟩
      refine ⟨R, ?_⟩
      have hinv : (R.toList.map chamonStabGen).prod * (R.toList.map chamonStabGen).prod = 1 := by
        generalize R.toList = L
        induction L with
        | nil => simp
        | cons s tl ih =>
          simp only [List.map_cons, List.prod_cons]
          calc chamonStabGen s * (tl.map chamonStabGen).prod *
                (chamonStabGen s * (tl.map chamonStabGen).prod)
              = chamonStabGen s * ((tl.map chamonStabGen).prod * chamonStabGen s) *
                  (tl.map chamonStabGen).prod := by group
            _ = chamonStabGen s * (chamonStabGen s * (tl.map chamonStabGen).prod) *
                  (tl.map chamonStabGen).prod := by rw [← hcomm_list s tl]
            _ = (chamonStabGen s * chamonStabGen s) *
                  ((tl.map chamonStabGen).prod * (tl.map chamonStabGen).prod) := by group
            _ = 1 := by rw [hsq s, ih, one_mul]
      exact inv_eq_of_mul_eq_one_right hinv
  · rintro ⟨R, rfl⟩
    have hL : ∀ L : List (ChamonStabSite αx αy αz),
        (L.map chamonStabGen).prod ∈ chamonStabilizer αx αy αz := by
      intro L
      induction L with
      | nil => exact (chamonStabilizer αx αy αz).one_mem
      | cons s tl ih =>
        rw [List.map_cons, List.prod_cons]
        exact (chamonStabilizer αx αy αz).mul_mem (chamonStabGen_mem s) ih
    exact hL R.toList

/-- **Stabilizer group soundness**: the Chamon stabilizer group $\mathcal{S}_{\mathcal{D}}$ is a
valid quantum stabilizer subgroup (`QuantumCode.IsStabilizerSubgroup`), i.e., an abelian subgroup
of the Pauli group excluding $-I$, for all $\alpha_x, \alpha_y, \alpha_z \ge 1$. -/
theorem isStabilizerSubgroup_chamonStabilizer (αx αy αz : ℕ)
    [NeZero αx] [NeZero αy] [NeZero αz] :
    IsStabilizerSubgroup (chamonStabilizer αx αy αz) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [chamonStabilizer, Subgroup.closure_le]
    rintro _ ⟨s, rfl⟩; exact (chamonStabGenPauli s).2
  · intro U hU V hV
    refine Subgroup.closure_induction (p := fun X _ => X * V = V * X) ?_ ?_ ?_ ?_ hU
    · rintro _ ⟨s, rfl⟩
      refine Subgroup.closure_induction
        (p := fun Y _ => chamonStabGen s * Y = Y * chamonStabGen s) ?_ ?_ ?_ ?_ hV
      · rintro _ ⟨s', rfl⟩; exact chamonStabGen_comm s s'
      · simp
      · intro a b _ _ ha hb
        calc chamonStabGen s * (a * b) = (chamonStabGen s * a) * b := by rw [mul_assoc]
          _ = (a * chamonStabGen s) * b := by rw [ha]
          _ = a * (chamonStabGen s * b) := by rw [mul_assoc]
          _ = a * (b * chamonStabGen s) := by rw [hb]
          _ = (a * b) * chamonStabGen s := by rw [mul_assoc]
      · intro a _ ha
        calc chamonStabGen s * a⁻¹ = a⁻¹ * (a * chamonStabGen s) * a⁻¹ := by group
          _ = a⁻¹ * (chamonStabGen s * a) * a⁻¹ := by rw [ha]
          _ = a⁻¹ * chamonStabGen s := by group
    · simp
    · intro a b _ _ ha hb
      calc (a * b) * V = a * (b * V) := by rw [mul_assoc]
        _ = a * (V * b) := by rw [hb]
        _ = (a * V) * b := by rw [← mul_assoc]
        _ = (V * a) * b := by rw [ha]
        _ = V * (a * b) := by rw [mul_assoc]
    · intro a _ ha
      calc a⁻¹ * V = a⁻¹ * (V * a) * a⁻¹ := by group
        _ = a⁻¹ * (a * V) * a⁻¹ := by rw [ha]
        _ = V * a⁻¹ := by group
  · intro hneg
    obtain ⟨R, hR⟩ := mem_chamonStabilizer_iff_exists_finset.mp hneg
    have hP : (R.toList.map chamonStabGenPauli).prod.1 = negOneUnitary (ChamonData αx αy αz) := by
      rw [coe_prod_chamonStabGenPauli, ← hR]
    have hrepr0 : Matrix.pauliSymplecticRepr (R.toList.map chamonStabGenPauli).prod = (0, 0) := by
      rw [Matrix.pauliSymplecticRepr_eq_iff]
      refine ⟨2, ?_⟩
      rw [hP, coe_negOneUnitary, Matrix.pauliOp_zero_zero]
      have hI2 : (Complex.I : ℂ) ^ (2 : ZMod 4).val = -1 := by
        change (Complex.I : ℂ) ^ 2 = -1; exact Complex.I_sq
      rw [hI2, neg_smul, one_smul]
    rw [pauliSymplecticRepr_prod_chamonStabGenPauli] at hrepr0
    have hX : ∑ s ∈ R, stabXVec s = 0 := by
      rw [← list_sum_map_toList]; exact congrArg Prod.fst hrepr0
    have hZ : ∑ s ∈ R, stabZVec s = 0 := by
      rw [← list_sum_map_toList]; exact congrArg Prod.snd hrepr0
    have h1 := congrArg (fun U : Matrix.pauliGroup (ChamonData αx αy αz) => U.1.1 0 0)
      (prod_chamonStabGen_eq_one_of_sum_zero R hX hZ)
    rw [hP, coe_negOneUnitary] at h1
    simp only [Matrix.neg_apply, Matrix.one_apply_eq] at h1
    norm_num at h1

/-! ### Common eigenspace $\mathcal{E}_r$ (`Section 2.2`, `main.tex:255–266`) -/

/-- Common eigenspace $\mathcal{E}_r = \{|\phi\rangle \in \mathcal{H}^{\otimes |\mathcal{D}|} \mid
S_s |\phi\rangle = r_s |\phi\rangle\}$ for a measurement outcome vector $r : \mathcal{A} \setminus
\mathcal{D} \to \{-1, 1\}$ (`main.tex:264`). -/
noncomputable def chamonEigenspace {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (r : ChamonStabSite αx αy αz → ℂ) :
    Submodule ℂ ((ChamonData αx αy αz → ZMod 2) → ℂ) :=
  ⨅ s : ChamonStabSite αx αy αz,
    LinearMap.ker ((chamonStabGen s).1.mulVecLin - r s • LinearMap.id)

theorem mem_chamonEigenspace_iff {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    {r : ChamonStabSite αx αy αz → ℂ} {ψ : (ChamonData αx αy αz → ZMod 2) → ℂ} :
    ψ ∈ chamonEigenspace r ↔
      ∀ s : ChamonStabSite αx αy αz, (chamonStabGen s).1 *ᵥ ψ = r s • ψ := by
  simp [chamonEigenspace, Submodule.mem_iInf, LinearMap.mem_ker, sub_eq_zero]

/-- For the all-$+1$ syndrome $r \equiv 1$, $\mathcal{E}_1$ coincides with the canonical
`QuantumCode.stabilizerCodespace (chamonStabilizer αx αy αz)`. -/
theorem chamonEigenspace_one_eq_stabilizerCodespace (αx αy αz : ℕ)
    [NeZero αx] [NeZero αy] [NeZero αz] :
    chamonEigenspace (αx := αx) (αy := αy) (αz := αz) (fun _ => 1) =
      stabilizerCodespace (chamonStabilizer αx αy αz) := by
  ext ψ
  rw [mem_chamonEigenspace_iff, mem_stabilizerCodespace_iff]
  constructor
  · intro h U hU
    refine Subgroup.closure_induction (p := fun V _ => V.1 *ᵥ ψ = ψ) ?_ ?_ ?_ ?_ hU
    · rintro _ ⟨s, rfl⟩; simpa using h s
    · simp
    · intro a b _ _ ha hb
      change (a.1 * b.1) *ᵥ ψ = ψ
      rw [← Matrix.mulVec_mulVec, hb, ha]
    · intro a _ ha
      have hunit : a.1ᴴ * a.1 = 1 := by
        simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp a.2
      change a.1ᴴ *ᵥ ψ = ψ
      calc a.1ᴴ *ᵥ ψ = a.1ᴴ *ᵥ (a.1 *ᵥ ψ) := by rw [ha]
        _ = (a.1ᴴ * a.1) *ᵥ ψ := by rw [Matrix.mulVec_mulVec]
        _ = ψ := by rw [hunit, Matrix.one_mulVec]
  · intro h s
    simpa using h (chamonStabGen s) (chamonStabGen_mem s)

/-! ### Symplectic $\mathbb{F}_2$-linear algebra bridge -/

/-- The $\mathbb{F}_2$-linear map sending a stabilizer selector
$f : \mathcal{A} \setminus \mathcal{D} \to \mathbb{F}_2$ to the symplectic pair
$\sum_s f(s) (\mathrm{stabXVec}\,s, \mathrm{stabZVec}\,s)$. -/
def chamonStabMap (αx αy αz : ℕ) [NeZero αx] [NeZero αy] [NeZero αz] :
    (ChamonStabSite αx αy αz → ZMod 2) →ₗ[ZMod 2]
      ((ChamonData αx αy αz → ZMod 2) × (ChamonData αx αy αz → ZMod 2)) where
  toFun f :=
    (∑ s : ChamonStabSite αx αy αz, f s • stabXVec s,
     ∑ s : ChamonStabSite αx αy αz, f s • stabZVec s)
  map_add' f g := by ext d <;> simp [add_smul, Finset.sum_add_distrib]
  map_smul' c f := by ext d <;> simp [smul_smul, Finset.smul_sum]

@[simp] theorem chamonStabMap_apply {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (f : ChamonStabSite αx αy αz → ZMod 2) :
    chamonStabMap αx αy αz f =
      (∑ s : ChamonStabSite αx αy αz, f s • stabXVec s,
       ∑ s : ChamonStabSite αx αy αz, f s • stabZVec s) := by rfl

/-- The symplectic subspace spanned by all Chamon stabilizer generators. -/
def chamonStabSpace (αx αy αz : ℕ) [NeZero αx] [NeZero αy] [NeZero αz] :
    Submodule (ZMod 2) ((ChamonData αx αy αz → ZMod 2) × (ChamonData αx αy αz → ZMod 2)) :=
  LinearMap.range (chamonStabMap αx αy αz)

theorem chamonStabSpace_def (αx αy αz : ℕ) [NeZero αx] [NeZero αy] [NeZero αz] :
    chamonStabSpace αx αy αz = LinearMap.range (chamonStabMap αx αy αz) := by rfl

theorem mem_chamonStabSpace_iff {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    {v : (ChamonData αx αy αz → ZMod 2) × (ChamonData αx αy αz → ZMod 2)} :
    v ∈ chamonStabSpace αx αy αz ↔
      ∃ R : Finset (ChamonStabSite αx αy αz),
        v = (∑ s ∈ R, stabXVec s, ∑ s ∈ R, stabZVec s) := by
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨Finset.univ.filter (fun s => f s = 1), ?_⟩
    ext d
    · simp only [chamonStabMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s => f s = 1)]
      have h0 : ∑ s ∈ Finset.univ.filter (fun s => ¬ f s = 1), f s * stabXVec s d = 0 := by
        refine Finset.sum_eq_zero fun s hs => ?_
        have hne : f s ≠ 1 := (Finset.mem_filter.mp hs).2
        have : f s = 0 := by generalize f s = c at hne ⊢; revert c hne; decide
        simp [this]
      rw [h0, add_zero]
      exact Finset.sum_congr rfl fun s hs => by rw [(Finset.mem_filter.mp hs).2, one_mul]
    · simp only [chamonStabMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s => f s = 1)]
      have h0 : ∑ s ∈ Finset.univ.filter (fun s => ¬ f s = 1), f s * stabZVec s d = 0 := by
        refine Finset.sum_eq_zero fun s hs => ?_
        have hne : f s ≠ 1 := (Finset.mem_filter.mp hs).2
        have : f s = 0 := by generalize f s = c at hne ⊢; revert c hne; decide
        simp [this]
      rw [h0, add_zero]
      exact Finset.sum_congr rfl fun s hs => by rw [(Finset.mem_filter.mp hs).2, one_mul]
  · rintro ⟨R, rfl⟩
    refine ⟨fun s => if s ∈ R then 1 else 0, ?_⟩
    ext d <;> simp [chamonStabMap]

/-- Exact symplectic characterization of membership in the normalizer $N(\mathcal{S}_{\mathcal{D}})$
(i.e. centralizer $\mathcal{C}(\mathcal{S}_{\mathcal{D}})$ in the Pauli group). -/
theorem mem_normalizer_chamon_iff {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (U : Matrix.pauliGroup (ChamonData αx αy αz)) :
    U ∈ Subgroup.normalizer
      ((chamonStabilizer αx αy αz).subgroupOf (Matrix.pauliGroup (ChamonData αx αy αz)) :
        Set (Matrix.pauliGroup (ChamonData αx αy αz))) ↔
      ∀ s : ChamonStabSite αx αy αz,
        symplecticPairing (stabXVec s) (stabZVec s)
          (Matrix.pauliSymplecticRepr U).1 (Matrix.pauliSymplecticRepr U).2 = 0 := by
  rw [(isStabilizerSubgroup_chamonStabilizer αx αy αz).mem_normalizer_iff_commute]
  constructor
  · intro h s
    have hc : Commute (chamonStabGenPauli s) U :=
      Subtype.ext (h (chamonStabGen s) (chamonStabGen_mem s)).symm
    have hsp := (Matrix.mem_pauliGroup_comm_iff (chamonStabGenPauli s) U).mp hc
    simpa [chamonStabGenPauli] using hsp
  · intro h V hV
    refine Subgroup.closure_induction (p := fun W _ => U.1 * W = W * U.1) ?_ ?_ ?_ ?_ hV
    · rintro _ ⟨s, rfl⟩
      have hsp : symplecticPairing (Matrix.pauliSymplecticRepr (chamonStabGenPauli s)).1
          (Matrix.pauliSymplecticRepr (chamonStabGenPauli s)).2
          (Matrix.pauliSymplecticRepr U).1 (Matrix.pauliSymplecticRepr U).2 = 0 := by
        simpa [chamonStabGenPauli] using h s
      exact (congrArg Subtype.val
        ((Matrix.mem_pauliGroup_comm_iff (chamonStabGenPauli s) U).mpr hsp).eq).symm
    · simp
    · intro a b _ _ ha hb
      calc U.1 * (a * b) = (U.1 * a) * b := by rw [mul_assoc]
        _ = (a * U.1) * b := by rw [ha]
        _ = a * (U.1 * b) := by rw [mul_assoc]
        _ = a * (b * U.1) := by rw [hb]
        _ = (a * b) * U.1 := by rw [mul_assoc]
    · intro a _ ha
      calc U.1 * a⁻¹ = a⁻¹ * (a * U.1) * a⁻¹ := by group
        _ = a⁻¹ * (U.1 * a) * a⁻¹ := by rw [ha]
        _ = a⁻¹ * U.1 := by group

/-- Exact symplectic characterization of membership in $Z(\mathcal{P}) \sqcup
\mathcal{S}_{\mathcal{D}}$: a Pauli operator is a stabilizer (up to phase) iff its symplectic
vector lies in `chamonStabSpace`. -/
theorem mem_center_sup_chamon_iff {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (U : Matrix.pauliGroup (ChamonData αx αy αz)) :
    U ∈ Subgroup.center (Matrix.pauliGroup (ChamonData αx αy αz)) ⊔
      (chamonStabilizer αx αy αz).subgroupOf (Matrix.pauliGroup (ChamonData αx αy αz)) ↔
      Matrix.pauliSymplecticRepr U ∈ chamonStabSpace αx αy αz := by
  rw [mem_center_sup_subgroupOf_iff, mem_chamonStabSpace_iff]
  have hp4 : (Complex.I : ℂ) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num
  have hadd : ∀ a b : ZMod 4, (Complex.I : ℂ) ^ a.val * Complex.I ^ b.val =
      Complex.I ^ (a + b).val := fun a b => by
    rw [← pow_add, ZMod.val_add]
    conv_lhs => rw [← Nat.mod_add_div (a.val + b.val) 4, pow_add, pow_mul, hp4, one_pow, mul_one]
  constructor
  · rintro ⟨r, V, hV, hUV⟩
    obtain ⟨R, rfl⟩ := mem_chamonStabilizer_iff_exists_finset.mp hV
    refine ⟨R, ?_⟩
    set W : Matrix.pauliGroup (ChamonData αx αy αz) := (R.toList.map chamonStabGenPauli).prod
    have hW1 : W.1 = (R.toList.map chamonStabGen).prod := coe_prod_chamonStabGenPauli R.toList
    have hreprW : Matrix.pauliSymplecticRepr W = (∑ s ∈ R, stabXVec s, ∑ s ∈ R, stabZVec s) := by
      rw [pauliSymplecticRepr_prod_chamonStabGenPauli, list_sum_map_toList, list_sum_map_toList]
    have hUW : Matrix.pauliSymplecticRepr U = Matrix.pauliSymplecticRepr W := by
      rw [Matrix.pauliSymplecticRepr_eq_iff]
      refine ⟨r + Matrix.pauliPhase W, ?_⟩
      rw [hUV, ← hW1, Matrix.pauliGroup_coe_eq_phase_smul_pauliOp W, smul_smul, hadd]
    rw [hUW, hreprW]
  · rintro ⟨R, hR⟩
    set W : Matrix.pauliGroup (ChamonData αx αy αz) := (R.toList.map chamonStabGenPauli).prod
    have hWmem : W.1 ∈ chamonStabilizer αx αy αz :=
      mem_chamonStabilizer_iff_exists_finset.mpr ⟨R, coe_prod_chamonStabGenPauli R.toList⟩
    have hreprW : Matrix.pauliSymplecticRepr W = Matrix.pauliSymplecticRepr U := by
      rw [hR, pauliSymplecticRepr_prod_chamonStabGenPauli, list_sum_map_toList, list_sum_map_toList]
    refine ⟨Matrix.pauliPhase U - Matrix.pauliPhase W, W.1, hWmem, ?_⟩
    rw [Matrix.pauliGroup_coe_eq_phase_smul_pauliOp U,
      Matrix.pauliGroup_coe_eq_phase_smul_pauliOp W, hreprW, smul_smul, hadd, sub_add_cancel]

/-- Exact cardinality of `chamonStabilizer` equals the cardinality of the symplectic subspace
`chamonStabSpace`. -/
theorem natCard_chamonStabilizer_eq_card_stabSpace (αx αy αz : ℕ)
    [NeZero αx] [NeZero αy] [NeZero αz] :
    Nat.card (chamonStabilizer αx αy αz) = Nat.card (chamonStabSpace αx αy αz) := by
  have hS := isStabilizerSubgroup_chamonStabilizer αx αy αz
  refine Nat.card_congr (Equiv.ofBijective
    (fun U : chamonStabilizer αx αy αz =>
      ⟨Matrix.pauliSymplecticRepr ⟨U.1, hS.1 U.2⟩,
        (mem_center_sup_chamon_iff ⟨U.1, hS.1 U.2⟩).mp (Subgroup.mem_sup_right U.2)⟩) ⟨?_, ?_⟩)
  · intro U V hUV
    have hUV' : Matrix.pauliSymplecticRepr ⟨U.1, hS.1 U.2⟩ =
        Matrix.pauliSymplecticRepr ⟨V.1, hS.1 V.2⟩ := congrArg Subtype.val hUV
    have hrepr : Matrix.pauliSymplecticRepr (⟨U.1, hS.1 U.2⟩ * ⟨V.1, hS.1 V.2⟩⁻¹) = (0, 0) := by
      have hinv : Matrix.pauliSymplecticRepr (⟨V.1, hS.1 V.2⟩⁻¹ :
          Matrix.pauliGroup (ChamonData αx αy αz)) =
          Matrix.pauliSymplecticRepr ⟨V.1, hS.1 V.2⟩ := by
        have hsq := hS.sq_eq_one V.2
        have : (⟨V.1, hS.1 V.2⟩⁻¹ : Matrix.pauliGroup (ChamonData αx αy αz)) =
            ⟨V.1, hS.1 V.2⟩ := by
          apply inv_eq_of_mul_eq_one_right
          apply Subtype.ext; simpa [sq] using hsq
        rw [this]
      rw [Matrix.pauliSymplecticRepr_mul, hinv, hUV']
      have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
      ext d <;> simp [h2]
    have hc : (⟨U.1 * V.1⁻¹, hS.1 ((chamonStabilizer αx αy αz).mul_mem U.2 (inv_mem V.2))⟩ :
        Matrix.pauliGroup (ChamonData αx αy αz)) ∈
        Subgroup.center (Matrix.pauliGroup (ChamonData αx αy αz)) :=
      Matrix.mem_center_pauliGroup_iff.mpr hrepr
    have heq1 : U.1 * V.1⁻¹ = 1 :=
      hS.eq_one_of_mem_center ((chamonStabilizer αx αy αz).mul_mem U.2 (inv_mem V.2)) hc
    exact Subtype.ext (mul_inv_eq_one.mp heq1)
  · rintro ⟨v, hv⟩
    obtain ⟨R, rfl⟩ := mem_chamonStabSpace_iff.mp hv
    set W : Matrix.pauliGroup (ChamonData αx αy αz) := (R.toList.map chamonStabGenPauli).prod
    have hWmem : W.1 ∈ chamonStabilizer αx αy αz :=
      mem_chamonStabilizer_iff_exists_finset.mpr ⟨R, coe_prod_chamonStabGenPauli R.toList⟩
    refine ⟨⟨W.1, hWmem⟩, Subtype.ext ?_⟩
    change Matrix.pauliSymplecticRepr W = _
    rw [pauliSymplecticRepr_prod_chamonStabGenPauli, list_sum_map_toList, list_sum_map_toList]

end

end Papers.arxiv_2303_05267
