module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Ercolessi, R. Fioresi, T. Weber, "The
   Geometry of Quantum Computing", arXiv:2312.14807 (v1), https://arxiv.org/abs/2312.14807, DOI:
   https://doi.org/10.1142/S0219887824400115. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_14807.Defs

/-!
# ZX-Calculus Spiders, T-Rules, C-Rules, and General S-Rules (`arXiv:2312.14807v1`)

This module formalizes Section 4.1 and the spider-calculus foundation of Section 4.2
(`QU-comp.tex`, ll. 1068–1343) of *The Geometry of Quantum Computing*:

1. **Basis evaluations and Figure 6 (`\label{fig:zx-elem}`)**: `zxDiamond` identities, green/red
   spider basis actions (`zSpider_allZeroVec`, `zSpider_allOneVec`, `xSpider_allPlusVec`,
   `xSpider_allMinusVec`), 1-qubit computational-basis evaluations (`fig6_green_unit`,
   `fig6_red_unit`, `fig6_green_counit`, `fig6_red_counit`, `fig6_green_phase`,
   `fig6_red_phase`), and explicit counterexamples refuting the $1/\sqrt{2}$ counit typos at
   `ll. 1163, 1169`.
2. **C-rules, T-rules, and general multi-wire S-rules**: Hadamard color-change conjugation
   (`c_rule_color_change`, `c_rule_color_change_symm`, `c_rule_hadamard_sq`), wire-permutation
   invariance (`t_rule_wire_id`, `t_rule_swap_involutive`, `t_rule_zSpider_perm`,
   `t_rule_xSpider_perm`), and general multi-wire spider fusion (`s_rule_green_general`,
   `s_rule_red_general`, `s_rule_green_comp`, `s_rule_red_comp`, `s_rule_green_id`,
   `s_rule_red_id`), plus `qubitTensorEquivNQubit2`.

## Source correspondence

* `QU-comp.tex` (`arXiv:2312.14807v1`), §4.1 (eqs.
  `\label{spiders}`, `\label{spiders2}`, Figure 6 `\label{fig:zx-elem}`) and §4.2
  (**T-rules**, **S-rules**, **C-rules**). See `README.md#formalization-notes`,
  `fig6_green_counit_half_sqrt2_counterexample`, and `fig6_red_counit_half_sqrt2_counterexample`.
-/

public section

namespace Papers.arxiv_2312_14807

open scoped TensorProduct BigOperators

/-! ### Section 4.1: Basis Identities, Hadamard Tensor, and Elementary 1-Qubit Table (Fig. 6) -/

section BasisAndHadamard

/-- Nonvanishing of $\lozenge = \sqrt{2} \in \mathbb{C}$. -/
lemma zxDiamond_ne_zero : zxDiamond ≠ 0 := by
  rw [zxDiamond_def]; exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
lemma zxDiamond_mul_self : zxDiamond * zxDiamond = 2 := by
  rw [zxDiamond_def, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
lemma zxDiamond_sq : zxDiamond ^ 2 = 2 := by rw [sq, zxDiamond_mul_self]

@[simp] lemma zxDiamond_mul_inv : zxDiamond * zxDiamond⁻¹ = 1 := mul_inv_cancel₀ zxDiamond_ne_zero
@[simp] lemma inv_mul_zxDiamond : zxDiamond⁻¹ * zxDiamond = 1 := inv_mul_cancel₀ zxDiamond_ne_zero
@[simp] lemma zxDiamond_mul_inv_mul (z : ℂ) : zxDiamond * (zxDiamond⁻¹ * z) = z := by
  rw [← mul_assoc, zxDiamond_mul_inv, one_mul]
@[simp] lemma inv_mul_zxDiamond_mul (z : ℂ) : zxDiamond⁻¹ * (zxDiamond * z) = z := by
  rw [← mul_assoc, inv_mul_zxDiamond, one_mul]
@[simp] lemma zxDiamond_mul_right_inv (z : ℂ) : zxDiamond * (z * zxDiamond⁻¹) = z := by
  rw [mul_comm z, zxDiamond_mul_inv_mul]
@[simp] lemma inv_zxDiamond_mul_right (z : ℂ) : zxDiamond⁻¹ * (z * zxDiamond) = z := by
  rw [mul_comm z, inv_mul_zxDiamond_mul]

@[simp] lemma norm_nQubitBasis {n : ℕ} (x : Fin n → Fin 2) : ‖nQubitBasis x‖ = 1 := by
  simp [nQubitBasis_def]
@[simp] lemma norm_allZeroVec (n : ℕ) : ‖allZeroVec n‖ = 1 := by simp [allZeroVec_def]
@[simp] lemma norm_allOneVec (n : ℕ) : ‖allOneVec n‖ = 1 := by simp [allOneVec_def]

@[simp] lemma inner_nQubitBasis_left {n : ℕ} (x : Fin n → Fin 2) (v : NQubitSpace n) :
    inner ℂ (nQubitBasis x) v = v x := by
  rw [PiLp.inner_apply, Finset.sum_eq_single x]
  · simp
  · intro y _ hy; simp [hy]
  · intro hx; exact False.elim (hx (Finset.mem_univ x))
@[simp] lemma inner_allZeroVec_left {n : ℕ} (v : NQubitSpace n) :
    inner ℂ (allZeroVec n) v = v (fun _ ↦ 0) := by rw [allZeroVec_def, inner_nQubitBasis_left]
@[simp] lemma inner_allOneVec_left {n : ℕ} (v : NQubitSpace n) :
    inner ℂ (allOneVec n) v = v (fun _ ↦ 1) := by rw [allOneVec_def, inner_nQubitBasis_left]
@[simp] lemma allZeroVec_apply {n : ℕ} (x : Fin n → Fin 2) :
    allZeroVec n x = if x = (fun _ ↦ 0) then 1 else 0 := by simp [allZeroVec_def]
@[simp] lemma allOneVec_apply {n : ℕ} (x : Fin n → Fin 2) :
    allOneVec n x = if x = (fun _ ↦ 1) then 1 else 0 := by simp [allOneVec_def]

lemma allZero_ne_allOne {n : ℕ} (hn : 1 ≤ n) :
    (fun _ : Fin n ↦ (0 : Fin 2)) ≠ (fun _ ↦ 1) := fun h ↦ absurd (congrFun h ⟨0, hn⟩) (by decide)
@[simp] private lemma const_zero_eq_const_one {n : ℕ} [NeZero n] :
    ((fun _ : Fin n ↦ (0 : Fin 2)) = fun _ ↦ 1) ↔ False :=
  iff_false_intro (allZero_ne_allOne (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)))
@[simp] private lemma const_one_eq_const_zero {n : ℕ} [NeZero n] :
    ((fun _ : Fin n ↦ (1 : Fin 2)) = fun _ ↦ 0) ↔ False :=
  iff_false_intro (allZero_ne_allOne (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))).symm
private lemma allZeroVec_apply_ones {n : ℕ} (hn : 1 ≤ n) : allZeroVec n (fun _ ↦ 1) = 0 := by
  rw [allZeroVec_apply]; exact ite_eq_right_iff.mpr fun h ↦ False.elim (allZero_ne_allOne hn h.symm)
private lemma allOneVec_apply_zeros {n : ℕ} (hn : 1 ≤ n) : allOneVec n (fun _ ↦ 0) = 0 := by
  rw [allOneVec_apply]; exact ite_eq_right_iff.mpr fun h ↦ False.elim (allZero_ne_allOne hn h)
@[simp] lemma allOneVec_zero : allOneVec 0 = allZeroVec 0 := by
  rw [allOneVec_def, allZeroVec_def]; congr 1; exact Subsingleton.elim _ _
private lemma nQubit_eq_sum_basis {n : ℕ} (v : NQubitSpace n) :
    v = ∑ x : Fin n → Fin 2, v x • nQubitBasis x := by ext y; simp
lemma nQubit_hom_ext {n : ℕ} {M : Type*} [AddCommMonoid M] [Module ℂ M]
    {f g : NQubitSpace n →ₗ[ℂ] M}
    (h : ∀ x : Fin n → Fin 2, f (nQubitBasis x) = g (nQubitBasis x)) : f = g := by
  ext v; rw [nQubit_eq_sum_basis v, map_sum, map_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [map_smul, map_smul, h x]

/-- Action of the green spider $Z_n^m(\alpha)$ on $|0\dots 0\rangle$ for $n \ge 1$. -/
theorem zSpider_allZeroVec {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (α : ℝ) :
    zSpider n m α (allZeroVec n) = allZeroVec m := by
  rw [zSpider_apply, inner_allZeroVec_left, inner_allOneVec_left, allZeroVec_apply_ones hn]; simp

/-- Action of the green spider $Z_n^m(\alpha)$ on $|1\dots 1\rangle$ for $n \ge 1$. -/
theorem zSpider_allOneVec {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (α : ℝ) :
    zSpider n m α (allOneVec n) = Complex.exp (Complex.I * α) • allOneVec m := by
  rw [zSpider_apply, inner_allZeroVec_left, inner_allOneVec_left, allOneVec_apply_zeros hn]; simp

/-- Action of $Z_n^m(\alpha)$ on basis states distinct from $|0^n\rangle$ and $|1^n\rangle$. -/
theorem zSpider_nQubitBasis_of_other {n m : ℕ} (α : ℝ) {x : Fin n → Fin 2}
    (hx0 : x ≠ fun _ ↦ 0) (hx1 : x ≠ fun _ ↦ 1) :
    zSpider n m α (nQubitBasis x) = 0 := by simp [Ne.symm hx0, Ne.symm hx1]

/-- The $n$-fold tensor power $H^{\otimes n} : \mathcal{H}_n \to \mathcal{H}_n$ of Hadamard. -/
noncomputable def hadamardNQubit (n : ℕ) : NQubitSpace n →ₗ[ℂ] NQubitSpace n where
  toFun v :=
    WithLp.toLp 2 fun y ↦ ∑ x : Fin n → Fin 2, (∏ i : Fin n, hadamardMat (y i) (x i)) * v x
  map_add' _ _ := by ext y; simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by ext y; simp [Finset.mul_sum, mul_left_comm]

@[simp] lemma hadamardNQubit_apply {n : ℕ} (v : NQubitSpace n) (y : Fin n → Fin 2) :
    hadamardNQubit n v y =
      ∑ x : Fin n → Fin 2, (∏ i : Fin n, hadamardMat (y i) (x i)) * v x := by rfl

private lemma hadamardMat_symm (a b : Fin 2) : hadamardMat a b = hadamardMat b a := by
  fin_cases a <;> fin_cases b <;> simp
private lemma star_hadamardMat (a b : Fin 2) :
    starRingEnd ℂ (hadamardMat a b) = hadamardMat a b := by
  fin_cases a <;> fin_cases b <;> simp [Complex.conj_ofReal]
private lemma inv_sqrt2_add_self :
    (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ + (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
private lemma sum_hadamardMat_mul (a c : Fin 2) :
    (∑ b : Fin 2, hadamardMat a b * hadamardMat b c) = if a = c then 1 else 0 := by
  fin_cases a <;> fin_cases c <;> (rw [Fin.sum_univ_two]; simp [inv_sqrt2_add_self])

/-- Involution property $H^{\otimes n} \circ H^{\otimes n} = \mathrm{id}_{\mathcal{H}_n}$. -/
@[simp] theorem hadamardNQubit_comp_self (n : ℕ) :
    hadamardNQubit n ∘ₗ hadamardNQubit n = LinearMap.id := by
  refine nQubit_hom_ext fun x ↦ ?_
  ext z
  have hinner : ∀ y : Fin n → Fin 2, hadamardNQubit n (nQubitBasis x) y =
      ∏ i : Fin n, hadamardMat (y i) (x i) := fun y ↦ by simp
  simp only [LinearMap.coe_comp, Function.comp_apply, hadamardNQubit_apply, hinner,
    ← Finset.prod_mul_distrib, LinearMap.id_apply, nQubitBasis_apply]
  rw [(Fintype.prod_sum fun (i : Fin n) (b : Fin 2) ↦
    hadamardMat (z i) b * hadamardMat b (x i)).symm]
  simp only [sum_hadamardMat_mul]
  by_cases hzx : z = x
  · subst hzx; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hzx
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])]
    exact (ite_eq_right_iff.mpr fun h ↦ False.elim (hzx h)).symm

@[simp] lemma hadamardNQubit_involutive {n : ℕ} (v : NQubitSpace n) :
    hadamardNQubit n (hadamardNQubit n v) = v := congr($(hadamardNQubit_comp_self n) v)

private lemma inner_hadamardNQubit_left {n : ℕ} (u v : NQubitSpace n) :
    inner ℂ (hadamardNQubit n u) v = inner ℂ u (hadamardNQubit n v) := by
  simp only [PiLp.inner_apply, hadamardNQubit_apply, RCLike.inner_apply, map_sum, map_mul,
    map_prod, star_hadamardMat, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [show (∏ i : Fin n, hadamardMat (y i) (x i)) = ∏ i : Fin n, hadamardMat (x i) (y i) from
    Finset.prod_congr rfl fun i _ ↦ hadamardMat_symm _ _]; ring

@[simp] lemma hadamardNQubit_allZeroVec (n : ℕ) :
    hadamardNQubit n (allZeroVec n) = allPlusVec n := by ext y; rw [allPlusVec_def]; simp
@[simp] lemma hadamardNQubit_allOneVec (n : ℕ) :
    hadamardNQubit n (allOneVec n) = allMinusVec n := by
  ext y
  have hterm : ∀ i : Fin n, hadamardMat (y i) 1 = (Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (y i).val := by
    intro i; generalize y i = b; fin_cases b <;> simp
  have hL : hadamardNQubit n (allOneVec n) y =
      ((Real.sqrt 2 : ℂ)⁻¹) ^ n * (-1 : ℂ) ^ ∑ i : Fin n, (y i).val := by
    rw [hadamardNQubit_apply]
    simp only [allOneVec_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Finset.prod_pow_eq_pow_sum]
  rw [hL, allMinusVec_def]; simp
@[simp] lemma hadamardNQubit_allPlusVec (n : ℕ) :
    hadamardNQubit n (allPlusVec n) = allZeroVec n := by
  rw [← hadamardNQubit_allZeroVec, hadamardNQubit_involutive]
@[simp] lemma hadamardNQubit_allMinusVec (n : ℕ) :
    hadamardNQubit n (allMinusVec n) = allOneVec n := by
  rw [← hadamardNQubit_allOneVec, hadamardNQubit_involutive]

/-- The **C-rule**: conjugating $Z_n^m(\alpha)$ by Hadamard tensors yields $X_n^m(\alpha)$. -/
theorem c_rule_color_change (n m : ℕ) (α : ℝ) :
    hadamardNQubit m ∘ₗ zSpider n m α ∘ₗ hadamardNQubit n = xSpider n m α := by
  ext v : 1
  have h0 : inner ℂ (allZeroVec n) (hadamardNQubit n v) = inner ℂ (allPlusVec n) v := by
    rw [← hadamardNQubit_allPlusVec, inner_hadamardNQubit_left, hadamardNQubit_involutive]
  have h1 : inner ℂ (allOneVec n) (hadamardNQubit n v) = inner ℂ (allMinusVec n) v := by
    rw [← hadamardNQubit_allMinusVec, inner_hadamardNQubit_left, hadamardNQubit_involutive]
  simp only [LinearMap.coe_comp, Function.comp_apply, zSpider_apply, map_add, map_smul,
    hadamardNQubit_allZeroVec, hadamardNQubit_allOneVec, h0, h1, xSpider_apply]

/-- Dual **C-rule**: conjugating $X_n^m(\alpha)$ by Hadamard tensors yields $Z_n^m(\alpha)$. -/
theorem c_rule_color_change_symm (n m : ℕ) (α : ℝ) :
    hadamardNQubit m ∘ₗ xSpider n m α ∘ₗ hadamardNQubit n = zSpider n m α := by
  rw [← c_rule_color_change]; ext v : 1; simp

/-- Single-qubit **C-rule** involution $H \circ H = \mathrm{id}_{\mathcal{H}_1}$. -/
theorem c_rule_hadamard_sq : hadamardNQubit 1 ∘ₗ hadamardNQubit 1 = LinearMap.id :=
  hadamardNQubit_comp_self 1

/-- The $n$-qubit Hadamard basis vector $H^{\otimes n}|x\rangle \in \mathcal{H}_n$. -/
noncomputable def nQubitHadamardBasis {n : ℕ} (x : Fin n → Fin 2) : NQubitSpace n :=
  hadamardNQubit n (nQubitBasis x)

/-- Action of the red spider $X_n^m(\alpha)$ on $|+\dots +\rangle$ for $n \ge 1$. -/
theorem xSpider_allPlusVec {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (α : ℝ) :
    xSpider n m α (allPlusVec n) = allPlusVec m := by
  rw [← c_rule_color_change]; simp [zSpider_allZeroVec hn]

/-- Action of the red spider $X_n^m(\alpha)$ on $|-\dots -\rangle$ for $n \ge 1$. -/
theorem xSpider_allMinusVec {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (α : ℝ) :
    xSpider n m α (allMinusVec n) = Complex.exp (Complex.I * α) • allMinusVec m := by
  rw [← c_rule_color_change]; simp [zSpider_allOneVec hn]

/-- Action of the red spider $X_n^m(\alpha)$ on Hadamard basis states other than $|\pm^n\rangle$. -/
theorem xSpider_nQubitHadamardBasis_of_other {n m : ℕ} (α : ℝ) {x : Fin n → Fin 2}
    (hx0 : x ≠ fun _ ↦ 0) (hx1 : x ≠ fun _ ↦ 1) :
    xSpider n m α (nQubitHadamardBasis x) = 0 := by
  rw [← c_rule_color_change, nQubitHadamardBasis]; simp [zSpider_nQubitBasis_of_other α hx0 hx1]

/-- Canonical $\mathbb{C}$-linear identification $\mathcal{H}_0 \simeq_{\mathbb{C}} \mathbb{C}$. -/
noncomputable def nQubit0EquivComplex : NQubitSpace 0 ≃ₗ[ℂ] ℂ where
  toFun v := v (fun _ ↦ 0)
  invFun c := c • allZeroVec 0
  left_inv v := by ext x; rw [Subsingleton.elim x (fun _ ↦ 0)]; simp
  right_inv _ := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma nQubit0EquivComplex_apply (v : NQubitSpace 0) :
    nQubit0EquivComplex v = v (fun _ ↦ 0) := by rfl
@[simp] lemma nQubit0EquivComplex_symm_apply (c : ℂ) :
    nQubit0EquivComplex.symm c = c • allZeroVec 0 := by rfl

/-- Canonical unitary identification $\mathcal{H} \simeq_{\mathbb{C}} \mathcal{H}_1$. -/
noncomputable def qubitEquivNQubit1 : QubitSpace ≃ₗᵢ[ℂ] NQubitSpace 1 where
  toFun u := WithLp.toLp 2 fun x ↦ u (x 0)
  invFun v := WithLp.toLp 2 fun b ↦ v (fun _ ↦ b)
  left_inv _ := by ext b; rfl
  right_inv v := by ext x; exact congrArg v (funext fun i ↦ by rw [Fin.eq_zero i])
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' u := by
    simp only [PiLp.norm_eq_of_L2]
    exact congrArg Real.sqrt (Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin 2)) fun b ↦ ‖u b‖ ^ 2)

@[simp] lemma qubitEquivNQubit1_apply (u : QubitSpace) (x : Fin 1 → Fin 2) :
    qubitEquivNQubit1 u x = u (x 0) := by rfl
@[simp] lemma qubitEquivNQubit1_symm_apply (v : NQubitSpace 1) (b : Fin 2) :
    qubitEquivNQubit1.symm v b = v (fun _ ↦ b) := by rfl
@[simp] lemma qubitEquivNQubit1_ket0 : qubitEquivNQubit1 ket0 = allZeroVec 1 := by
  ext x
  have hx : (x = fun _ ↦ 0) ↔ x 0 = 0 :=
    ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩
  simp only [qubitEquivNQubit1_apply, allZeroVec_apply, hx]
  generalize x 0 = b; fin_cases b <;> simp
@[simp] lemma qubitEquivNQubit1_ket1 : qubitEquivNQubit1 ket1 = allOneVec 1 := by
  ext x
  have hx : (x = fun _ ↦ 1) ↔ x 0 = 1 :=
    ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩
  simp only [qubitEquivNQubit1_apply, allOneVec_apply, hx]
  generalize x 0 = b; fin_cases b <;> simp
@[simp] lemma qubitEquivNQubit1_symm_allZeroVec : qubitEquivNQubit1.symm (allZeroVec 1) = ket0 := by
  rw [← qubitEquivNQubit1_ket0, LinearIsometryEquiv.symm_apply_apply]
@[simp] lemma qubitEquivNQubit1_symm_allOneVec : qubitEquivNQubit1.symm (allOneVec 1) = ket1 := by
  rw [← qubitEquivNQubit1_ket1, LinearIsometryEquiv.symm_apply_apply]

/-- Single-qubit Hadamard decomposition $|+\rangle = \lozenge^{-1}(|0\rangle + |1\rangle)$. -/
lemma ketPlus_eq_zxDiamond_inv : ketPlus = zxDiamond⁻¹ • (ket0 + ket1) := by
  ext b; rw [ketPlus_def, zxDiamond_def]
  fin_cases b <;> simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
/-- Single-qubit Hadamard decomposition $|-\rangle = \lozenge^{-1}(|0\rangle - |1\rangle)$. -/
lemma ketMinus_eq_zxDiamond_inv : ketMinus = zxDiamond⁻¹ • (ket0 - ket1) := by
  ext b; rw [ketMinus_def, zxDiamond_def]
  fin_cases b <;> simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- Agreement of `hadamardNQubit 1` with `Matrix.toEuclideanLin hadamardMat` under
`qubitEquivNQubit1`. -/
theorem hadamardNQubit1_conj_eq :
    qubitEquivNQubit1.symm.toLinearMap ∘ₗ hadamardNQubit 1 ∘ₗ qubitEquivNQubit1.toLinearMap =
      Matrix.toEuclideanLin hadamardMat := by
  ext u b; change hadamardNQubit 1 (qubitEquivNQubit1 u) (fun _ ↦ b) = _
  rw [hadamardNQubit_apply, Matrix.toLpLin_apply]
  simp only [Matrix.mulVec, dotProduct, Fin.prod_univ_one, Fin.isValue, qubitEquivNQubit1_apply]
  exact Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin 2)) fun c ↦ hadamardMat b c * u c

@[simp] lemma qubitEquivNQubit1_ketPlus : qubitEquivNQubit1 ketPlus = allPlusVec 1 := by
  rw [ketPlus_def, ← hadamardNQubit1_conj_eq]; simp
@[simp] lemma qubitEquivNQubit1_ketMinus : qubitEquivNQubit1 ketMinus = allMinusVec 1 := by
  rw [ketMinus_def, ← hadamardNQubit1_conj_eq]; simp
@[simp] lemma qubitEquivNQubit1_symm_allPlusVec :
    qubitEquivNQubit1.symm (allPlusVec 1) = ketPlus := by
  rw [← qubitEquivNQubit1_ketPlus, LinearIsometryEquiv.symm_apply_apply]
@[simp] lemma qubitEquivNQubit1_symm_allMinusVec :
    qubitEquivNQubit1.symm (allMinusVec 1) = ketMinus := by
  rw [← qubitEquivNQubit1_ketMinus, LinearIsometryEquiv.symm_apply_apply]
@[simp] lemma inner_ket0_left (v : QubitSpace) : inner ℂ ket0 v = v 0 := by
  rw [← qubitEquivNQubit1.inner_map_map, qubitEquivNQubit1_ket0, inner_allZeroVec_left,
    qubitEquivNQubit1_apply]
@[simp] lemma inner_ket1_left (v : QubitSpace) : inner ℂ ket1 v = v 1 := by
  rw [← qubitEquivNQubit1.inner_map_map, qubitEquivNQubit1_ket1, inner_allOneVec_left,
    qubitEquivNQubit1_apply]

lemma qubit_hom_ext {M : Type*} [AddCommMonoid M] [Module ℂ M]
    {f g : QubitSpace →ₗ[ℂ] M} (h0 : f ket0 = g ket0) (h1 : f ket1 = g ket1) : f = g := by
  ext v; rw [qubit_eq_ket0_add_ket1 v]; simp [h0, h1]
lemma nQubit1_hom_ext {M : Type*} [AddCommMonoid M] [Module ℂ M]
    {f g : NQubitSpace 1 →ₗ[ℂ] M} (h0 : f (allZeroVec 1) = g (allZeroVec 1))
    (h1 : f (allOneVec 1) = g (allOneVec 1)) : f = g := by
  ext v
  have hv : v = v (fun _ ↦ 0) • allZeroVec 1 + v (fun _ ↦ 1) • allOneVec 1 := by
    rw [← qubitEquivNQubit1_ket0, ← qubitEquivNQubit1_ket1, ← map_smul, ← map_smul, ← map_add]
    simpa [qubitEquivNQubit1_symm_apply] using
      congrArg qubitEquivNQubit1 (qubit_eq_ket0_add_ket1 (qubitEquivNQubit1.symm v))
  rw [hv]; simp [h0, h1]
lemma nQubit1_hadamard_hom_ext {M : Type*} [AddCommMonoid M] [Module ℂ M]
    {f g : NQubitSpace 1 →ₗ[ℂ] M} (hp : f (allPlusVec 1) = g (allPlusVec 1))
    (hm : f (allMinusVec 1) = g (allMinusVec 1)) : f = g := by
  have hcomp : f ∘ₗ hadamardNQubit 1 = g ∘ₗ hadamardNQubit 1 :=
    nQubit1_hom_ext (by simpa using hp) (by simpa using hm)
  ext v; simpa using congr($hcomp (hadamardNQubit 1 v))
@[simp] lemma allPlusVec_zero : allPlusVec 0 = allZeroVec 0 := by
  rw [← hadamardNQubit_allZeroVec]; ext x
  rw [hadamardNQubit_apply, Finset.sum_eq_single (fun _ ↦ 0)]
  · rw [Subsingleton.elim x (fun _ ↦ 0)]; simp
  · intro y _ hy; exact False.elim (hy (Subsingleton.elim _ _))
  · intro h; exact False.elim (h (Finset.mem_univ _))
@[simp] lemma allMinusVec_zero : allMinusVec 0 = allZeroVec 0 := by
  rw [← hadamardNQubit_allOneVec, allOneVec_zero, hadamardNQubit_allZeroVec, allPlusVec_zero]

/-- Green unit spider $Z_0^1(0)$: $|0\rangle + |1\rangle = \sqrt{2}|+\rangle$. -/
theorem fig6_green_unit :
    qubitEquivNQubit1.symm (zSpider 0 1 0 (allZeroVec 0)) = ket0 + ket1 ∧
      ket0 + ket1 = zxDiamond • ketPlus :=
  ⟨by simp, by rw [ketPlus_eq_zxDiamond_inv, smul_smul, zxDiamond_mul_inv, one_smul]⟩

/-- Red unit spider $X_0^1(0)$: $|+\rangle + |-\rangle = \sqrt{2}|0\rangle$. -/
theorem fig6_red_unit :
    qubitEquivNQubit1.symm (xSpider 0 1 0 (allZeroVec 0)) = ketPlus + ketMinus ∧
      ketPlus + ketMinus = zxDiamond • ket0 := by
  refine ⟨by simp, ?_⟩
  rw [ketPlus_eq_zxDiamond_inv, ketMinus_eq_zxDiamond_inv, ← smul_add, add_add_sub_cancel,
    ← two_smul ℂ ket0, ← zxDiamond_mul_self, smul_smul, inv_mul_zxDiamond_mul]

lemma ketPlus_sub_ketMinus : ketPlus - ketMinus = zxDiamond • ket1 := by
  rw [ketPlus_eq_zxDiamond_inv, ketMinus_eq_zxDiamond_inv, ← smul_sub, add_sub_sub_cancel,
    ← two_smul ℂ ket1, ← zxDiamond_mul_self, smul_smul, inv_mul_zxDiamond_mul]

/-- Green counit spider $Z_1^0(0)$: $\langle 0| + \langle 1| = \sqrt{2}\langle +|$. -/
theorem fig6_green_counit (v : QubitSpace) :
    nQubit0EquivComplex (zSpider 1 0 0 (qubitEquivNQubit1 v)) = inner ℂ (ket0 + ket1) v ∧
      inner ℂ (ket0 + ket1) v = zxDiamond * inner ℂ ketPlus v := by
  have h1 : nQubit0EquivComplex (zSpider 1 0 0 (qubitEquivNQubit1 v)) = v 0 + v 1 := by simp
  have h2 : inner ℂ (ket0 + ket1) v = v 0 + v 1 := by simp [inner_add_left]
  refine ⟨h1.trans h2.symm, ?_⟩
  rw [ketPlus_eq_zxDiamond_inv, inner_smul_left, starRingEnd_apply,
    show star zxDiamond⁻¹ = zxDiamond⁻¹ by
      rw [zxDiamond_def, star_inv₀, Complex.star_def, Complex.conj_ofReal],
    zxDiamond_mul_inv_mul]

/-- Counterexample refuting the $\frac{1}{\sqrt{2}}\langle +|$ coefficient for $Z_1^0(0)$. -/
theorem fig6_green_counit_half_sqrt2_counterexample :
    nQubit0EquivComplex (zSpider 1 0 0 (qubitEquivNQubit1 ket0)) ≠
      zxDiamond⁻¹ * inner ℂ ketPlus ket0 := by
  have hL : nQubit0EquivComplex (zSpider 1 0 0 (qubitEquivNQubit1 ket0)) = 1 := by
    rw [(fig6_green_counit ket0).1]; simp [inner_add_left]
  have hc : zxDiamond * inner ℂ ketPlus ket0 = 1 := by
    simpa [inner_add_left] using (fig6_green_counit ket0).2.symm
  have hR : zxDiamond⁻¹ * inner ℂ ketPlus ket0 = (2 : ℂ)⁻¹ := by
    calc zxDiamond⁻¹ * inner ℂ ketPlus ket0 =
        (zxDiamond * zxDiamond)⁻¹ * (zxDiamond * inner ℂ ketPlus ket0) := by
          field_simp [zxDiamond_ne_zero]
      _ = (2 : ℂ)⁻¹ := by rw [zxDiamond_mul_self, hc, mul_one]
  rw [hL, hR]; norm_num

/-- Red counit spider $X_1^0(0)$: $\langle +| + \langle -| = \sqrt{2}\langle 0|$. -/
theorem fig6_red_counit (v : QubitSpace) :
    nQubit0EquivComplex (xSpider 1 0 0 (qubitEquivNQubit1 v)) = inner ℂ (ketPlus + ketMinus) v ∧
      inner ℂ (ketPlus + ketMinus) v = zxDiamond * inner ℂ ket0 v := by
  have hp : inner ℂ (allPlusVec 1) (qubitEquivNQubit1 v) = inner ℂ ketPlus v := by
    rw [← qubitEquivNQubit1_ketPlus, qubitEquivNQubit1.inner_map_map]
  have hm : inner ℂ (allMinusVec 1) (qubitEquivNQubit1 v) = inner ℂ ketMinus v := by
    rw [← qubitEquivNQubit1_ketMinus, qubitEquivNQubit1.inner_map_map]
  refine ⟨by simp [hp, hm, inner_add_left], ?_⟩
  rw [fig6_red_unit.2, inner_smul_left, starRingEnd_apply,
    show star zxDiamond = zxDiamond by rw [zxDiamond_def, Complex.star_def, Complex.conj_ofReal]]

/-- Counterexample refuting the $\frac{1}{\sqrt{2}}\langle 0|$ coefficient for $X_1^0(0)$. -/
theorem fig6_red_counit_half_sqrt2_counterexample :
    nQubit0EquivComplex (xSpider 1 0 0 (qubitEquivNQubit1 ket0)) ≠
      zxDiamond⁻¹ * inner ℂ ket0 ket0 := by
  have hL : nQubit0EquivComplex (xSpider 1 0 0 (qubitEquivNQubit1 ket0)) = zxDiamond := by
    rw [(fig6_red_counit ket0).1, (fig6_red_counit ket0).2]; simp
  rw [hL, show zxDiamond⁻¹ * inner ℂ ket0 ket0 = zxDiamond⁻¹ by simp]; intro hEq
  have h2 := congrArg (zxDiamond * ·) hEq
  simp only [zxDiamond_mul_self, zxDiamond_mul_inv] at h2; norm_num at h2

/-- Single-qubit green phase gate `|0⟩⟨0| + exp(iα)|1⟩⟨1|`. -/
noncomputable def qubitZPhase (α : ℝ) : QubitSpace →ₗ[ℂ] QubitSpace :=
  (InnerProductSpace.rankOne ℂ ket0 ket0 : QubitSpace →ₗ[ℂ] QubitSpace) +
    Complex.exp (Complex.I * α) •
      (InnerProductSpace.rankOne ℂ ket1 ket1 : QubitSpace →ₗ[ℂ] QubitSpace)

/-- Single-qubit red phase gate `|+⟩⟨+| + exp(iα)|-⟩⟨-|`. -/
noncomputable def qubitXPhase (α : ℝ) : QubitSpace →ₗ[ℂ] QubitSpace :=
  (InnerProductSpace.rankOne ℂ ketPlus ketPlus : QubitSpace →ₗ[ℂ] QubitSpace) +
    Complex.exp (Complex.I * α) •
      (InnerProductSpace.rankOne ℂ ketMinus ketMinus : QubitSpace →ₗ[ℂ] QubitSpace)

/-- Green 1-in-1-out spider $Z_1^1(\alpha)$ equals $Z_\alpha$ under `qubitEquivNQubit1`. -/
theorem fig6_green_phase (α : ℝ) :
    qubitEquivNQubit1.symm.toLinearMap ∘ₗ zSpider 1 1 α ∘ₗ qubitEquivNQubit1.toLinearMap =
      qubitZPhase α := by ext v : 1; simp [qubitZPhase, smul_smul]

/-- Red 1-in-1-out spider $X_1^1(\alpha)$ equals $X_\alpha$ under `qubitEquivNQubit1`. -/
theorem fig6_red_phase (α : ℝ) :
    qubitEquivNQubit1.symm.toLinearMap ∘ₗ xSpider 1 1 α ∘ₗ qubitEquivNQubit1.toLinearMap =
      qubitXPhase α := by
  ext v : 1
  have hp : inner ℂ (allPlusVec 1) (qubitEquivNQubit1 v) = inner ℂ ketPlus v := by
    rw [← qubitEquivNQubit1_ketPlus, qubitEquivNQubit1.inner_map_map]
  have hm : inner ℂ (allMinusVec 1) (qubitEquivNQubit1 v) = inner ℂ ketMinus v := by
    rw [← qubitEquivNQubit1_ketMinus, qubitEquivNQubit1.inner_map_map]
  simp [qubitXPhase, hp, hm, smul_smul]

/-- At phase $\pi$, the green phase gate $Z_\pi$ coincides with the Pauli $Z$ gate. -/
theorem qubitZPhase_pi : qubitZPhase Real.pi = Matrix.toEuclideanLin pauliZ := by
  have hexp : Complex.exp (Complex.I * Real.pi) = -1 := by
    rw [mul_comm]; exact Complex.exp_pi_mul_I
  refine qubit_hom_ext ?_ ?_ <;>
    (ext b; fin_cases b <;>
      simp [qubitZPhase, hexp, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct])

end BasisAndHadamard

/-! ### Section 4.2: T-Rule (Wire Permutations) and S-Rules (General Spider Fusion) -/

section TRuleAndSRule

/-- Wire-permutation operator on $\mathcal{H}_n$ associated to $\sigma \in S_n$. -/
noncomputable def permWires {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    NQubitSpace n →ₗ[ℂ] NQubitSpace n where
  toFun v := WithLp.toLp 2 fun x ↦ v (x ∘ σ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma permWires_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : NQubitSpace n)
    (x : Fin n → Fin 2) : permWires σ v x = v (x ∘ σ) := by rfl

/-- Two-wire swap operator $\tau : \mathcal{H}_2 \to \mathcal{H}_2$. -/
noncomputable def swapWires : NQubitSpace 2 →ₗ[ℂ] NQubitSpace 2 := permWires (Equiv.swap 0 1)

/-- **T-rule** wire-straightening identity: the identity wire permutation acts as `id`. -/
@[simp] theorem t_rule_wire_id (n : ℕ) : permWires (1 : Equiv.Perm (Fin n)) = LinearMap.id := by
  ext v x; rfl

/-- **T-rule** functoriality: composing wire permutations multiplies permutations. -/
theorem permWires_comp {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    permWires σ ∘ₗ permWires τ = permWires (σ * τ) := by ext v x; rfl

/-- **T-rule** double-twist identity: swapping two wires twice yields `LinearMap.id`. -/
@[simp] theorem t_rule_swap_involutive : swapWires ∘ₗ swapWires = LinearMap.id := by
  rw [swapWires, permWires_comp, Equiv.swap_mul_self, t_rule_wire_id]

@[simp] lemma permWires_allZeroVec {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permWires σ (allZeroVec n) = allZeroVec n := by
  ext x
  have hx : (x ∘ σ = fun _ ↦ 0) ↔ x = fun _ ↦ 0 :=
    ⟨fun h ↦ funext fun i ↦ by simpa using congrFun h (σ.symm i),
     fun h ↦ funext fun i ↦ congrFun h (σ i)⟩
  simp [hx]
@[simp] lemma permWires_allOneVec {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permWires σ (allOneVec n) = allOneVec n := by
  ext x
  have hx : (x ∘ σ = fun _ ↦ 1) ↔ x = fun _ ↦ 1 :=
    ⟨fun h ↦ funext fun i ↦ by simpa using congrFun h (σ.symm i),
     fun h ↦ funext fun i ↦ congrFun h (σ i)⟩
  simp [hx]

private lemma permWires_comm_hadamardNQubit {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permWires σ ∘ₗ hadamardNQubit n = hadamardNQubit n ∘ₗ permWires σ := by
  ext v y
  simp only [LinearMap.coe_comp, Function.comp_apply, permWires_apply, hadamardNQubit_apply]
  refine (Equiv.sum_comp (Equiv.arrowCongr σ.symm (Equiv.refl (Fin 2)))
    (fun x ↦ (∏ i : Fin n, hadamardMat (y (σ i)) (x i)) * v x)).symm.trans ?_
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  change (∏ i : Fin n, hadamardMat (y (σ i)) (x (σ i))) * v (x ∘ σ) = _
  congr 1; exact Equiv.prod_comp σ fun i ↦ hadamardMat (y i) (x i)

/-- **T-rule** for green spiders: permuting legs of $Z_n^m(\alpha)$ leaves the map unchanged. -/
theorem t_rule_zSpider_perm {n m : ℕ} (α : ℝ) (σ_in : Equiv.Perm (Fin n))
    (σ_out : Equiv.Perm (Fin m)) :
    permWires σ_out ∘ₗ zSpider n m α ∘ₗ permWires σ_in = zSpider n m α := by
  ext v : 1; simp [Function.comp_def]

/-- **T-rule** for red spiders: permuting legs of $X_n^m(\alpha)$ leaves the map unchanged. -/
theorem t_rule_xSpider_perm {n m : ℕ} (α : ℝ) (σ_in : Equiv.Perm (Fin n))
    (σ_out : Equiv.Perm (Fin m)) :
    permWires σ_out ∘ₗ xSpider n m α ∘ₗ permWires σ_in = xSpider n m α := by
  rw [← c_rule_color_change]; ext v : 1
  have h1 := congr($(permWires_comm_hadamardNQubit σ_in) v)
  have h2 := congr($(t_rule_zSpider_perm α σ_in σ_out) (hadamardNQubit n v))
  have h3 := congr($(permWires_comm_hadamardNQubit σ_out)
    (zSpider n m α (hadamardNQubit n (permWires σ_in v))))
  simp only [LinearMap.coe_comp, Function.comp_apply] at h1 h2 h3 ⊢; rw [h3, ← h1, h2]

/-- Canonical wire-count cast `NQubitSpace n ≃ₗ[ℂ] NQubitSpace m` along `h : n = m`. -/
noncomputable def castNQubit {n m : ℕ} (h : n = m) : NQubitSpace n ≃ₗ[ℂ] NQubitSpace m where
  toFun v := WithLp.toLp 2 fun x ↦ v (x ∘ finCongr h)
  invFun w := WithLp.toLp 2 fun y ↦ w (y ∘ finCongr h.symm)
  left_inv _ := by ext y; rfl
  right_inv _ := by ext x; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma castNQubit_apply {n m : ℕ} (h : n = m) (v : NQubitSpace n) (x : Fin m → Fin 2) :
    castNQubit h v x = v (x ∘ finCongr h) := by rfl
@[simp] lemma castNQubit_hadamard_apply {n m : ℕ} (h : n = m) (v : NQubitSpace n) :
    castNQubit h (hadamardNQubit n v) = hadamardNQubit m (castNQubit h v) := by subst h; rfl

/-- Left register restriction `(Fin (n₁ + n₂) → Fin 2) → (Fin n₁ → Fin 2)`. -/
def splitLeft {n₁ n₂ : ℕ} (x : Fin (n₁ + n₂) → Fin 2) : Fin n₁ → Fin 2 :=
  fun i ↦ x (Fin.castAdd n₂ i)

/-- Right register restriction `(Fin (n₁ + n₂) → Fin 2) → (Fin n₂ → Fin 2)`. -/
def splitRight {n₁ n₂ : ℕ} (x : Fin (n₁ + n₂) → Fin 2) : Fin n₂ → Fin 2 :=
  fun j ↦ x (Fin.natAdd n₁ j)

lemma splitLeft_apply {n₁ n₂ : ℕ} (x : Fin (n₁ + n₂) → Fin 2) (i : Fin n₁) :
    splitLeft x i = x (Fin.castAdd n₂ i) := by rfl

lemma splitRight_apply {n₁ n₂ : ℕ} (x : Fin (n₁ + n₂) → Fin 2) (j : Fin n₂) :
    splitRight x j = x (Fin.natAdd n₁ j) := by rfl

@[simp] lemma splitLeft_const {n₁ n₂ : ℕ} (b : Fin 2) :
    splitLeft (n₁ := n₁) (n₂ := n₂) (fun _ ↦ b) = fun _ ↦ b := by
  ext i; rw [splitLeft_apply]
@[simp] lemma splitRight_const {n₁ n₂ : ℕ} (b : Fin 2) :
    splitRight (n₁ := n₁) (n₂ := n₂) (fun _ ↦ b) = fun _ ↦ b := by
  ext j; rw [splitRight_apply]

private def splitEquiv (n₁ n₂ : ℕ) :
    (Fin (n₁ + n₂) → Fin 2) ≃ (Fin n₁ → Fin 2) × (Fin n₂ → Fin 2) where
  toFun x := (splitLeft x, splitRight x)
  invFun p := Fin.addCases p.1 p.2
  left_inv x := by
    ext k; exact Fin.addCases (fun _ ↦ by simp [splitLeft]) (fun _ ↦ by simp [splitRight]) k
  right_inv p := by ext i <;> simp [splitLeft, splitRight]

/-- Parallel tensor product $F \otimes G : \mathcal{H}_{n_1+n_2} \to \mathcal{H}_{m_1+m_2}$. -/
noncomputable def tensorNQubitMap {n₁ m₁ n₂ m₂ : ℕ} (F : NQubitSpace n₁ →ₗ[ℂ] NQubitSpace m₁)
    (G : NQubitSpace n₂ →ₗ[ℂ] NQubitSpace m₂) :
    NQubitSpace (n₁ + n₂) →ₗ[ℂ] NQubitSpace (m₁ + m₂) where
  toFun w := WithLp.toLp 2 fun y ↦ ∑ x : Fin (n₁ + n₂) → Fin 2,
    F (nQubitBasis (splitLeft x)) (splitLeft y) *
      G (nQubitBasis (splitRight x)) (splitRight y) * w x
  map_add' _ _ := by ext y; simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by ext y; simp [Finset.mul_sum, mul_left_comm, ← mul_assoc]

@[simp] lemma tensorNQubitMap_apply {n₁ m₁ n₂ m₂ : ℕ} (F : NQubitSpace n₁ →ₗ[ℂ] NQubitSpace m₁)
    (G : NQubitSpace n₂ →ₗ[ℂ] NQubitSpace m₂) (w : NQubitSpace (n₁ + n₂))
    (y : Fin (m₁ + m₂) → Fin 2) :
    tensorNQubitMap F G w y = ∑ x : Fin (n₁ + n₂) → Fin 2,
      F (nQubitBasis (splitLeft x)) (splitLeft y) *
        G (nQubitBasis (splitRight x)) (splitRight y) * w x := by rfl

/-- Tensor product of state vectors $u \otimes v \in \mathcal{H}_{n_1 + n_2}$. -/
noncomputable def tensorNQubitVec {n₁ n₂ : ℕ} (u : NQubitSpace n₁) (v : NQubitSpace n₂) :
    NQubitSpace (n₁ + n₂) := WithLp.toLp 2 fun x ↦ u (splitLeft x) * v (splitRight x)

@[simp] lemma tensorNQubitVec_apply {n₁ n₂ : ℕ} (u : NQubitSpace n₁) (v : NQubitSpace n₂)
    (x : Fin (n₁ + n₂) → Fin 2) :
    tensorNQubitVec u v x = u (splitLeft x) * v (splitRight x) := by rfl

@[simp] lemma nQubitBasis_eq_tensor {n₁ n₂ : ℕ} (x : Fin (n₁ + n₂) → Fin 2) :
    nQubitBasis x = tensorNQubitVec (nQubitBasis (splitLeft x)) (nQubitBasis (splitRight x)) := by
  ext y
  have hiff : (y = x) ↔ splitLeft y = splitLeft x ∧ splitRight y = splitRight x :=
    ⟨fun h ↦ by subst h; exact ⟨rfl, rfl⟩,
     fun ⟨h1, h2⟩ ↦ (splitEquiv n₁ n₂).injective (Prod.ext h1 h2)⟩
  simp only [nQubitBasis_apply, tensorNQubitVec_apply]
  by_cases hy : y = x
  · subst hy; simp
  · by_cases h1 : splitLeft y = splitLeft x
    · simp [hy, h1, show splitRight y ≠ splitRight x from fun h2 ↦ hy (hiff.mpr ⟨h1, h2⟩)]
    · simp [hy, h1]
@[simp] lemma tensorNQubitVec_allZero (n₁ n₂ : ℕ) :
    tensorNQubitVec (allZeroVec n₁) (allZeroVec n₂) = allZeroVec (n₁ + n₂) := by
  rw [allZeroVec_def, allZeroVec_def, allZeroVec_def, nQubitBasis_eq_tensor]; rfl
@[simp] lemma tensorNQubitVec_allOne (n₁ n₂ : ℕ) :
    tensorNQubitVec (allOneVec n₁) (allOneVec n₂) = allOneVec (n₁ + n₂) := by
  rw [allOneVec_def, allOneVec_def, allOneVec_def, nQubitBasis_eq_tensor]; rfl

@[simp] lemma tensorNQubitMap_vec {n₁ m₁ n₂ m₂ : ℕ} (F : NQubitSpace n₁ →ₗ[ℂ] NQubitSpace m₁)
    (G : NQubitSpace n₂ →ₗ[ℂ] NQubitSpace m₂) (u : NQubitSpace n₁) (v : NQubitSpace n₂) :
    tensorNQubitMap F G (tensorNQubitVec u v) = tensorNQubitVec (F u) (G v) := by
  ext y; simp only [tensorNQubitMap_apply, tensorNQubitVec_apply]
  have hsum := Equiv.sum_comp (splitEquiv n₁ n₂) fun p ↦
    F (nQubitBasis p.1) (splitLeft y) * G (nQubitBasis p.2) (splitRight y) * (u p.1 * v p.2)
  dsimp [splitEquiv] at hsum; rw [hsum, Fintype.sum_prod_type]
  have hF : F u (splitLeft y) = ∑ x₁ : Fin n₁ → Fin 2, u x₁ * F (nQubitBasis x₁) (splitLeft y) := by
    conv_lhs => rw [nQubit_eq_sum_basis u, map_sum]
    simp
  have hG : G v (splitRight y) =
      ∑ x₂ : Fin n₂ → Fin 2, v x₂ * G (nQubitBasis x₂) (splitRight y) := by
    conv_lhs => rw [nQubit_eq_sum_basis v, map_sum]
    simp
  rw [hF, hG, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦ by ring

/-- Interchange law `(F₂ ⊗ G₂) ∘ (F₁ ⊗ G₁) = (F₂ ∘ F₁) ⊗ (G₂ ∘ G₁)`. -/
theorem tensorNQubitMap_comp {n₁ k₁ m₁ n₂ k₂ m₂ : ℕ}
    (F₂ : NQubitSpace k₁ →ₗ[ℂ] NQubitSpace m₁) (G₂ : NQubitSpace k₂ →ₗ[ℂ] NQubitSpace m₂)
    (F₁ : NQubitSpace n₁ →ₗ[ℂ] NQubitSpace k₁) (G₁ : NQubitSpace n₂ →ₗ[ℂ] NQubitSpace k₂) :
    tensorNQubitMap F₂ G₂ ∘ₗ tensorNQubitMap F₁ G₁ = tensorNQubitMap (F₂ ∘ₗ F₁) (G₂ ∘ₗ G₁) :=
  nQubit_hom_ext fun x ↦ by rw [nQubitBasis_eq_tensor x]; simp

@[simp] theorem tensorNQubitMap_id (n₁ n₂ : ℕ) :
    tensorNQubitMap (LinearMap.id : NQubitSpace n₁ →ₗ[ℂ] NQubitSpace n₁)
        (LinearMap.id : NQubitSpace n₂ →ₗ[ℂ] NQubitSpace n₂) = LinearMap.id :=
  nQubit_hom_ext fun x ↦ by rw [nQubitBasis_eq_tensor x]; simp

theorem hadamardNQubit_add (n₁ n₂ : ℕ) :
    hadamardNQubit (n₁ + n₂) = tensorNQubitMap (hadamardNQubit n₁) (hadamardNQubit n₂) := by
  refine nQubit_hom_ext fun x ↦ ?_
  rw [nQubitBasis_eq_tensor x, tensorNQubitMap_vec, ← nQubitBasis_eq_tensor]; ext y
  simp only [hadamardNQubit_apply, nQubitBasis_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, tensorNQubitVec_apply]
  exact Fin.prod_univ_add fun i ↦ hadamardMat (y i) (x i)

@[simp] lemma tensorNQubitVec_allPlus (n₁ n₂ : ℕ) :
    tensorNQubitVec (allPlusVec n₁) (allPlusVec n₂) = allPlusVec (n₁ + n₂) := by
  rw [← hadamardNQubit_allZeroVec, ← hadamardNQubit_allZeroVec n₂,
    ← hadamardNQubit_allZeroVec (n₁ + n₂), hadamardNQubit_add, ← tensorNQubitMap_vec,
    tensorNQubitVec_allZero]
@[simp] lemma tensorNQubitVec_allMinus (n₁ n₂ : ℕ) :
    tensorNQubitVec (allMinusVec n₁) (allMinusVec n₂) = allMinusVec (n₁ + n₂) := by
  rw [← hadamardNQubit_allOneVec, ← hadamardNQubit_allOneVec n₂,
    ← hadamardNQubit_allOneVec (n₁ + n₂), hadamardNQubit_add, ← tensorNQubitMap_vec,
    tensorNQubitVec_allOne]

@[simp] lemma castNQubit_assoc_vec {m₁ k n₂ : ℕ} (a : NQubitSpace m₁) (b : NQubitSpace k)
    (c : NQubitSpace n₂) :
    castNQubit (Nat.add_assoc m₁ k n₂) (tensorNQubitVec (tensorNQubitVec a b) c) =
      tensorNQubitVec a (tensorNQubitVec b c) := by
  ext x; simp only [castNQubit_apply, tensorNQubitVec_apply]
  have h1 : splitLeft (splitLeft (x ∘ finCongr (Nat.add_assoc m₁ k n₂))) = splitLeft x := rfl
  have h2 : splitRight (splitLeft (x ∘ finCongr (Nat.add_assoc m₁ k n₂))) =
      splitLeft (splitRight x) :=
    funext fun i ↦ congrArg x (Fin.ext (by simp [Fin.castAdd, Fin.natAdd]))
  have h3 : splitRight (x ∘ finCongr (Nat.add_assoc m₁ k n₂)) = splitRight (splitRight x) :=
    funext fun i ↦ congrArg x (Fin.ext (by simp [Fin.natAdd]; omega))
  rw [h1, h2, h3, mul_assoc]

/-- General green **S-rule**: fusing two green spiders connected by $k \ge 1$ wires sums phases. -/
theorem s_rule_green_general (n₁ m₁ k n₂ m₂ : ℕ) (hk : 1 ≤ k) (α β : ℝ) :
    tensorNQubitMap (LinearMap.id : NQubitSpace m₁ →ₗ[ℂ] NQubitSpace m₁) (zSpider (k + n₂) m₂ β) ∘ₗ
        (castNQubit (Nat.add_assoc m₁ k n₂)).toLinearMap ∘ₗ
        tensorNQubitMap (zSpider n₁ (m₁ + k) α)
          (LinearMap.id : NQubitSpace n₂ →ₗ[ℂ] NQubitSpace n₂) =
      zSpider (n₁ + n₂) (m₁ + m₂) (α + β) := by
  have : NeZero k := ⟨Nat.ne_of_gt hk⟩
  refine nQubit_hom_ext fun x ↦ ?_
  rw [nQubitBasis_eq_tensor x]
  simp only [LinearMap.coe_comp, Function.comp_apply, tensorNQubitMap_vec, LinearMap.id_apply,
    zSpider_apply, inner_allZeroVec_left, inner_allOneVec_left, ← tensorNQubitVec_allZero m₁ k,
    ← tensorNQubitVec_allOne m₁ k]
  have hlin (c₁ c₂ : ℂ) (u₁ u₂ : NQubitSpace (m₁ + k)) (v : NQubitSpace n₂) :
      tensorNQubitVec (c₁ • u₁ + c₂ • u₂) v =
        c₁ • tensorNQubitVec u₁ v + c₂ • tensorNQubitVec u₂ v := by ext y; simp [add_mul, mul_assoc]
  have hsmulR (c : ℂ) (a : NQubitSpace m₁) (b : NQubitSpace m₂) :
      tensorNQubitVec a (c • b) = c • tensorNQubitVec a b := by ext y; simp [mul_left_comm]
  simp only [hlin, map_add, map_smul, LinearEquiv.coe_coe, castNQubit_assoc_vec,
    tensorNQubitMap_vec, LinearMap.id_apply]
  have hL : zSpider (k + n₂) m₂ β (tensorNQubitVec (allZeroVec k) (nQubitBasis (splitRight x))) =
      nQubitBasis (splitRight x) (fun _ ↦ 0) • allZeroVec m₂ := by simp [zSpider_apply]
  have hR : zSpider (k + n₂) m₂ β (tensorNQubitVec (allOneVec k) (nQubitBasis (splitRight x))) =
      (Complex.exp (Complex.I * β) * nQubitBasis (splitRight x) (fun _ ↦ 1)) • allOneVec m₂ := by
    simp [zSpider_apply]
  rw [hL, hR, hsmulR, hsmulR, smul_smul, smul_smul, tensorNQubitVec_allZero, tensorNQubitVec_allOne]
  simp only [tensorNQubitVec_apply, splitLeft_const, splitRight_const, Complex.ofReal_add, mul_add,
    Complex.exp_add]; congr 2; ring

/-- General red **S-rule**: fusing two red spiders connected by $k \ge 1$ wires sums phases. -/
theorem s_rule_red_general (n₁ m₁ k n₂ m₂ : ℕ) (hk : 1 ≤ k) (α β : ℝ) :
    tensorNQubitMap (LinearMap.id : NQubitSpace m₁ →ₗ[ℂ] NQubitSpace m₁) (xSpider (k + n₂) m₂ β) ∘ₗ
        (castNQubit (Nat.add_assoc m₁ k n₂)).toLinearMap ∘ₗ
        tensorNQubitMap (xSpider n₁ (m₁ + k) α)
          (LinearMap.id : NQubitSpace n₂ →ₗ[ℂ] NQubitSpace n₂) =
      xSpider (n₁ + n₂) (m₁ + m₂) (α + β) := by
  rw [← c_rule_color_change (k + n₂) m₂ β, ← c_rule_color_change n₁ (m₁ + k) α,
    ← c_rule_color_change (n₁ + n₂) (m₁ + m₂) (α + β)]
  have hL : tensorNQubitMap (LinearMap.id : NQubitSpace m₁ →ₗ[ℂ] NQubitSpace m₁)
      (hadamardNQubit m₂ ∘ₗ zSpider (k + n₂) m₂ β ∘ₗ hadamardNQubit (k + n₂)) =
      hadamardNQubit (m₁ + m₂) ∘ₗ tensorNQubitMap LinearMap.id (zSpider (k + n₂) m₂ β) ∘ₗ
        hadamardNQubit (m₁ + (k + n₂)) := by
    rw [hadamardNQubit_add m₁ m₂, hadamardNQubit_add m₁ (k + n₂), tensorNQubitMap_comp,
      ← LinearMap.comp_assoc, tensorNQubitMap_comp]; congr 1; ext v : 1; simp
  have hR : tensorNQubitMap (hadamardNQubit (m₁ + k) ∘ₗ zSpider n₁ (m₁ + k) α ∘ₗ hadamardNQubit n₁)
      (LinearMap.id : NQubitSpace n₂ →ₗ[ℂ] NQubitSpace n₂) =
      hadamardNQubit ((m₁ + k) + n₂) ∘ₗ tensorNQubitMap (zSpider n₁ (m₁ + k) α) LinearMap.id ∘ₗ
        hadamardNQubit (n₁ + n₂) := by
    rw [hadamardNQubit_add (m₁ + k) n₂, hadamardNQubit_add n₁ n₂, tensorNQubitMap_comp,
      ← LinearMap.comp_assoc, tensorNQubitMap_comp]; congr 1; ext v : 1; simp
  rw [hL, hR, ← s_rule_green_general n₁ m₁ k n₂ m₂ hk α β]; ext v : 1; simp

/-- Direct $k$-wire composition **S-rule** for green spiders ($k \ge 1$). -/
theorem s_rule_green_comp {n k m : ℕ} (hk : 1 ≤ k) (α β : ℝ) :
    zSpider k m β ∘ₗ zSpider n k α = zSpider n m (α + β) := by
  ext v : 1
  simp only [LinearMap.coe_comp, Function.comp_apply, zSpider_apply, map_add, map_smul,
    zSpider_allZeroVec hk, zSpider_allOneVec hk, inner_allZeroVec_left, inner_allOneVec_left,
    smul_smul, Complex.ofReal_add, mul_add, Complex.exp_add]
  congr 2; ring

/-- Direct $k$-wire composition **S-rule** for red spiders ($k \ge 1$). -/
theorem s_rule_red_comp {n k m : ℕ} (hk : 1 ≤ k) (α β : ℝ) :
    xSpider k m β ∘ₗ xSpider n k α = xSpider n m (α + β) := by
  rw [← c_rule_color_change k m β, ← c_rule_color_change n k α, ← c_rule_color_change n m (α + β)]
  ext v : 1
  have hs := congr($(s_rule_green_comp (n := n) (m := m) hk α β) (hadamardNQubit n v))
  simpa [LinearMap.coe_comp, Function.comp_apply] using congrArg (hadamardNQubit m) hs

/-- Phase-0 green identity **S-rule**: $Z_1^1(0) = \mathrm{id}_{\mathcal{H}_1}$. -/
@[simp] theorem s_rule_green_id : zSpider 1 1 0 = LinearMap.id :=
  nQubit1_hom_ext (by simp [-zSpider_apply, zSpider_allZeroVec (le_refl 1) 1 0])
    (by simp [-zSpider_apply, zSpider_allOneVec (le_refl 1) 1 0])

/-- Phase-0 red identity **S-rule**: $X_1^1(0) = \mathrm{id}_{\mathcal{H}_1}$. -/
@[simp] theorem s_rule_red_id : xSpider 1 1 0 = LinearMap.id := by
  rw [← c_rule_color_change, s_rule_green_id, LinearMap.id_comp, hadamardNQubit_comp_self]

end TRuleAndSRule

/-! ### Two-Qubit Tensor Equivalence `QubitSpace ⊗[ℂ] QubitSpace ≃ₗ[ℂ] NQubitSpace 2` -/

lemma qubit_tensor_hom_ext {M : Type*} [AddCommMonoid M] [Module ℂ M]
    {f g : QubitSpace ⊗[ℂ] QubitSpace →ₗ[ℂ] M}
    (h00 : f (ket0 ⊗ₜ[ℂ] ket0) = g (ket0 ⊗ₜ[ℂ] ket0))
    (h01 : f (ket0 ⊗ₜ[ℂ] ket1) = g (ket0 ⊗ₜ[ℂ] ket1))
    (h10 : f (ket1 ⊗ₜ[ℂ] ket0) = g (ket1 ⊗ₜ[ℂ] ket0))
    (h11 : f (ket1 ⊗ₜ[ℂ] ket1) = g (ket1 ⊗ₜ[ℂ] ket1)) : f = g :=
  TensorProduct.ext <| qubit_hom_ext (qubit_hom_ext h00 h01) (qubit_hom_ext h10 h11)

private def bitPair (b₀ b₁ : Fin 2) : Fin 2 → Fin 2 :=
  Fin.addCases (n := 1) (fun _ ↦ b₀) (fun _ ↦ b₁)
@[simp] private lemma bitPair_zero (b₀ b₁ : Fin 2) : bitPair b₀ b₁ 0 = b₀ := rfl
@[simp] private lemma bitPair_one (b₀ b₁ : Fin 2) : bitPair b₀ b₁ 1 = b₁ := rfl
@[simp] private lemma splitLeft_bitPair (b₀ b₁ : Fin 2) :
    splitLeft (n₁ := 1) (n₂ := 1) (bitPair b₀ b₁) = fun _ ↦ b₀ :=
  funext fun i ↦ by rw [Fin.eq_zero i]; rfl
@[simp] private lemma splitRight_bitPair (b₀ b₁ : Fin 2) :
    splitRight (n₁ := 1) (n₂ := 1) (bitPair b₀ b₁) = fun _ ↦ b₁ :=
  funext fun i ↦ by rw [Fin.eq_zero i]; rfl
@[simp] private lemma bitPair_eq_iff (a₀ a₁ b₀ b₁ : Fin 2) :
    bitPair a₀ a₁ = bitPair b₀ b₁ ↔ a₀ = b₀ ∧ a₁ = b₁ :=
  ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩, fun ⟨h0, h1⟩ ↦ by subst h0 h1; rfl⟩
@[simp] private lemma bitPair_eq_const (a₀ a₁ b : Fin 2) :
    (bitPair a₀ a₁ = fun _ ↦ b) ↔ a₀ = b ∧ a₁ = b :=
  ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩, fun ⟨h0, h1⟩ ↦ by ext k; fin_cases k <;> simp [h0, h1]⟩
@[simp] private lemma const_eq_bitPair (b a₀ a₁ : Fin 2) :
    ((fun _ ↦ b) = bitPair a₀ a₁) ↔ b = a₀ ∧ b = a₁ := by
  rw [eq_comm, bitPair_eq_const]; simp [eq_comm]

private noncomputable def qubitTensorToNQubit2 : QubitSpace ⊗[ℂ] QubitSpace →ₗ[ℂ] NQubitSpace 2 :=
  TensorProduct.lift
    { toFun := fun u ↦
        { toFun := fun v ↦ tensorNQubitVec (qubitEquivNQubit1 u) (qubitEquivNQubit1 v)
          map_add' := fun _ _ ↦ by ext x; simp [mul_add]
          map_smul' := fun _ _ ↦ by ext x; simp [mul_left_comm] }
      map_add' := fun _ _ ↦ by ext v x; simp [add_mul]
      map_smul' := fun _ _ ↦ by ext v x; simp [mul_assoc] }
@[simp] private lemma qubitTensorToNQubit2_tmul (u v : QubitSpace) :
    qubitTensorToNQubit2 (u ⊗ₜ[ℂ] v) =
      tensorNQubitVec (qubitEquivNQubit1 u) (qubitEquivNQubit1 v) := rfl

private noncomputable def nQubit2ToQubitTensor :
    NQubitSpace 2 →ₗ[ℂ] QubitSpace ⊗[ℂ] QubitSpace where
  toFun w :=
    w (bitPair 0 0) • (ket0 ⊗ₜ[ℂ] ket0) + w (bitPair 0 1) • (ket0 ⊗ₜ[ℂ] ket1) +
      w (bitPair 1 0) • (ket1 ⊗ₜ[ℂ] ket0) + w (bitPair 1 1) • (ket1 ⊗ₜ[ℂ] ket1)
  map_add' _ _ := by simp [add_smul]; abel
  map_smul' _ _ := by simp [smul_add, smul_smul]
@[simp] private lemma nQubit2ToQubitTensor_apply (w : NQubitSpace 2) :
    nQubit2ToQubitTensor w =
      w (bitPair 0 0) • (ket0 ⊗ₜ[ℂ] ket0) + w (bitPair 0 1) • (ket0 ⊗ₜ[ℂ] ket1) +
        w (bitPair 1 0) • (ket1 ⊗ₜ[ℂ] ket0) + w (bitPair 1 1) • (ket1 ⊗ₜ[ℂ] ket1) := rfl

/-- Canonical $\mathbb{C}$-linear equivalence `QubitSpace ⊗[ℂ] QubitSpace ≃ₗ[ℂ] NQubitSpace 2`. -/
noncomputable def qubitTensorEquivNQubit2 : QubitSpace ⊗[ℂ] QubitSpace ≃ₗ[ℂ] NQubitSpace 2 :=
  LinearEquiv.ofLinearMap qubitTensorToNQubit2 nQubit2ToQubitTensor
    (nQubit_hom_ext fun x ↦ by
      have hx : x = bitPair (x 0) (x 1) := by ext k; fin_cases k <;> rfl
      ext y; have hy : y = bitPair (y 0) (y 1) := by ext k; fin_cases k <;> rfl
      rw [hx, hy]; generalize x 0 = a₀; generalize x 1 = a₁
      generalize y 0 = b₀; generalize y 1 = b₁
      fin_cases a₀ <;> fin_cases a₁ <;> fin_cases b₀ <;> fin_cases b₁ <;> simp)
    (qubit_tensor_hom_ext (by simp) (by simp) (by simp) (by simp))

@[simp] lemma qubitTensorEquivNQubit2_tmul (u v : QubitSpace) :
    qubitTensorEquivNQubit2 (u ⊗ₜ[ℂ] v) =
      tensorNQubitVec (qubitEquivNQubit1 u) (qubitEquivNQubit1 v) := by
  simp [qubitTensorEquivNQubit2]
lemma qubitTensorEquivNQubit2_ket0_ket0 :
    qubitTensorEquivNQubit2 (ket0 ⊗ₜ[ℂ] ket0) = allZeroVec 2 := by simp
lemma qubitTensorEquivNQubit2_ket1_ket1 :
    qubitTensorEquivNQubit2 (ket1 ⊗ₜ[ℂ] ket1) = allOneVec 2 := by simp
@[simp] lemma qubitTensorEquivNQubit2_symm_allZeroVec :
    qubitTensorEquivNQubit2.symm (allZeroVec 2) = ket0 ⊗ₜ[ℂ] ket0 := by
  rw [← qubitTensorEquivNQubit2_ket0_ket0, LinearEquiv.symm_apply_apply]
@[simp] lemma qubitTensorEquivNQubit2_symm_allOneVec :
    qubitTensorEquivNQubit2.symm (allOneVec 2) = ket1 ⊗ₜ[ℂ] ket1 := by
  rw [← qubitTensorEquivNQubit2_ket1_ket1, LinearEquiv.symm_apply_apply]


end Papers.arxiv_2312_14807

end
