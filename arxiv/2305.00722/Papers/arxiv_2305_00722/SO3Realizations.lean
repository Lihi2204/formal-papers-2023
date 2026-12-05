module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Breuillard, "An exposition of
   Jordan's original proof of his theorem on finite subgroups of $\GL_n(\C)$", arXiv:2305.00722,
   https://arxiv.org/abs/2305.00722. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00722.SO3Classification

/-!
# Explicit Realizations of the Finite Subgroups of $\mathrm{SO}_3(\mathbb{R})$

This module proves finiteness and constructs canonical group isomorphisms for the explicit
finite subgroups of $\mathrm{SO}_3(\mathbb{R})$ defined in `SO3Subgroups` (`cyclicSO3`,
`dihedralSO3`, `tetrahedralSO3`, `octahedralSO3`, and `icosahedralSO3`), assembling them into
`SO3FiniteType.subgroup_finite_and_equiv` and `exists_so3_subgroup_of_type`.

## Main declarations

- `cyclicSO3_finite_and_equiv`: finiteness and isomorphism
  `cyclicSO3 m hm ≃* Multiplicative (ZMod m)` for `1 ≤ m`.
- `dihedralSO3_finite_and_equiv`: finiteness and isomorphism
  `dihedralSO3 m hm ≃* DihedralGroup m` for `2 ≤ m`.
- `octahedralSO3_finite_and_equiv`: finiteness and isomorphism
  `octahedralSO3 ≃* Equiv.Perm (Fin 4)`.
- `tetrahedralSO3_finite_and_equiv`: finiteness and isomorphism
  `tetrahedralSO3 ≃* alternatingGroup (Fin 4)`.
- `icosahedralSO3_finite_and_equiv`: finiteness and isomorphism
  `icosahedralSO3 ≃* alternatingGroup (Fin 5)`.
- `SO3FiniteType.subgroup_finite_and_equiv`: every canonical subgroup `t.subgroup` is finite and
  isomorphic to `t.Carrier`.
- `exists_so3_subgroup_of_type`: existence of a finite subgroup of $\mathrm{SO}_3(\mathbb{R})$
  isomorphic to `t.Carrier` for every `t : SO3FiniteType`.

## Source correspondence

- `main.tex` (`\label{sec5}`, lines 496–548).
-/

public section

namespace Papers.arxiv_2305_00722

open scoped BigOperators Matrix

private lemma rotZ_val (θ : ℝ) :
    (rotZ θ).1 = !![Real.cos θ, -Real.sin θ, 0; Real.sin θ, Real.cos θ, 0; 0, 0, 1] := rfl
private lemma flipX_val : flipX.1 = !![1, 0, 0; 0, -1, 0; 0, 0, -1] := rfl
private lemma octRotZ_val : octRotZ.1 = !![0, -1, 0; 1, 0, 0; 0, 0, 1] := rfl
private lemma octCycle_val : octCycle.1 = !![0, 0, 1; 1, 0, 0; 0, 1, 0] := rfl
private lemma octFlipZ_val : octFlipZ.1 = !![-1, 0, 0; 0, -1, 0; 0, 0, 1] := by
  change (octRotZ ^ 2).1 = _; rw [sq, Submonoid.coe_mul, octRotZ_val]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
private lemma icoPhi_eq : icoPhi = (1 + Real.sqrt 5) / 2 := rfl
private lemma icoPsi_eq : icoPsi = (1 - Real.sqrt 5) / 2 := rfl
private lemma icoRot3_val : icoRot3.1 = !![-1 / 2, icoPhi / 2, icoPsi / 2;
    -icoPhi / 2, icoPsi / 2, 1 / 2; -icoPsi / 2, 1 / 2, icoPhi / 2] := rfl
private lemma dihedralSO3_eq (m : ℕ) (hm : 2 ≤ m) :
    dihedralSO3 m hm = Subgroup.closure ({rotZ (2 * Real.pi / m), flipX} : Set SO3) := rfl
private lemma octahedralSO3_eq :
    octahedralSO3 = Subgroup.closure ({octRotZ, octCycle} : Set SO3) := rfl
private lemma tetrahedralSO3_eq :
    tetrahedralSO3 = Subgroup.closure ({octFlipZ, octCycle} : Set SO3) := rfl

/-- `cyclicSO3 m hm` is finite and isomorphic to `Multiplicative (ZMod m)`. -/
theorem cyclicSO3_finite_and_equiv (m : ℕ) (hm : 1 ≤ m) :
    Finite (cyclicSO3 m hm) ∧ Nonempty (cyclicSO3 m hm ≃* Multiplicative (ZMod m)) := by
  have : NeZero m := ⟨by omega⟩
  have hord : orderOf (rotZ (2 * Real.pi / m)) = m := orderOf_rotZ_two_pi_div hm
  let g : cyclicSO3 m hm := ⟨rotZ (2 * Real.pi / m), Subgroup.mem_zpowers _⟩
  have hg_ord : orderOf g = m :=
    (Subgroup.orderOf_mk (rotZ (2 * Real.pi / m)) (Subgroup.mem_zpowers _)).trans hord
  have hgm : g ^ m = 1 := by have h1 := pow_orderOf_eq_one g; rwa [hg_ord] at h1
  have hpow_mod : ∀ k : ℕ, g ^ (k % m) = g ^ k := fun k => by
    conv_rhs => rw [← Nat.mod_add_div k m, pow_add, pow_mul, hgm, one_pow, mul_one]
  let φ : Multiplicative (ZMod m) →* cyclicSO3 m hm :=
    { toFun := fun x => g ^ (Multiplicative.toAdd x).val
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [toAdd_mul, ZMod.val_add, ← pow_add]; exact hpow_mod _ }
  have hφ_inj : Function.Injective φ := fun x y hxy => by
    change g ^ (Multiplicative.toAdd x).val = g ^ (Multiplicative.toAdd y).val at hxy
    have ha : (Multiplicative.toAdd x).val < m := ZMod.val_lt _
    have hb : (Multiplicative.toAdd y).val < m := ZMod.val_lt _
    have hval : (Multiplicative.toAdd x).val = (Multiplicative.toAdd y).val := by
      rcases le_total (Multiplicative.toAdd x).val (Multiplicative.toAdd y).val with hle | hle
      · have h1 : g ^ ((Multiplicative.toAdd y).val - (Multiplicative.toAdd x).val) = 1 :=
          mul_right_cancel (by rw [pow_sub_mul_pow g hle, hxy, one_mul])
        have hdvd0 := orderOf_dvd_iff_pow_eq_one.mpr h1; rw [hg_ord] at hdvd0
        have h0 := Nat.eq_zero_of_dvd_of_lt hdvd0 (by omega); omega
      · have h1 : g ^ ((Multiplicative.toAdd x).val - (Multiplicative.toAdd y).val) = 1 :=
          mul_right_cancel (by rw [pow_sub_mul_pow g hle, hxy, one_mul])
        have hdvd0 := orderOf_dvd_iff_pow_eq_one.mpr h1; rw [hg_ord] at hdvd0
        have h0 := Nat.eq_zero_of_dvd_of_lt hdvd0 (by omega); omega
    exact Multiplicative.toAdd.injective (ZMod.val_injective m hval)
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨_, k, rfl⟩
    let r : ℕ := (k % (m : ℤ)).toNat
    have hr_lt : r < m := by
      have hpos : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr (by omega)
      have h1 := Int.emod_nonneg k (ne_of_gt hpos)
      have h2 := Int.emod_lt_of_pos k hpos
      omega
    have hk_eq : k = (r : ℤ) + (m : ℤ) * (k / (m : ℤ)) := by
      have hdiv := Int.emod_add_mul_ediv k (m : ℤ)
      have hr_cast : (r : ℤ) = k % (m : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg k (by omega))
      linarith
    refine ⟨Multiplicative.ofAdd (r : ZMod m), Subtype.ext ?_⟩
    change (g ^ ((r : ZMod m).val)).1 = rotZ (2 * Real.pi / m) ^ k
    rw [ZMod.val_natCast_of_lt hr_lt, hk_eq, zpow_add, zpow_mul, zpow_natCast, zpow_natCast,
      show (rotZ (2 * Real.pi / m)) ^ m = (g ^ m).1 from rfl, hgm, OneMemClass.coe_one,
      one_zpow, mul_one]; rfl
  let e : Multiplicative (ZMod m) ≃* cyclicSO3 m hm := MulEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
  exact ⟨Finite.of_equiv _ e.toEquiv, ⟨e.symm⟩⟩

/-- `dihedralSO3 m hm` is finite and isomorphic to `DihedralGroup m`. -/
theorem dihedralSO3_finite_and_equiv (m : ℕ) (hm : 2 ≤ m) :
    Finite (dihedralSO3 m hm) ∧ Nonempty (dihedralSO3 m hm ≃* DihedralGroup m) := by
  have : NeZero m := ⟨by omega⟩
  let ρ := rotZ (2 * Real.pi / m)
  let φ : DihedralGroup m →* SO3 :=
    dihedralHomOfGenerators hm ρ flipX (orderOf_rotZ_two_pi_div (by omega)) flipX_sq
      (flipX_conj_rotZ _)
  have hφ_inj : Function.Injective φ :=
    dihedralHomOfGenerators_injective hm ρ flipX (orderOf_rotZ_two_pi_div (by omega)) flipX_sq
      (flipX_conj_rotZ _) fun i hi => by
      have h22 := congr_arg (fun A : SO3 => A.1 2 2) hi
      simp only [ρ, rotZ_pow] at h22
      simp [flipX_val, rotZ_val, Matrix.mul_apply, Fin.sum_univ_three] at h22; norm_num at h22
  have hrange_eq : φ.range = dihedralSO3 m hm := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      rcases x with i | i
      · dsimp [φ]; rw [dihedralHomOfGenerators_r]
        exact Subgroup.pow_mem _ (Subgroup.subset_closure (Set.mem_insert _ _)) _
      · dsimp [φ]; rw [dihedralHomOfGenerators_sr]
        exact Subgroup.mul_mem _
          (Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          (Subgroup.pow_mem _ (Subgroup.subset_closure (Set.mem_insert _ _)) _)
    · rw [dihedralSO3_eq, Subgroup.closure_le]
      intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact ⟨.r 1, by
          dsimp [φ]
          rw [dihedralHomOfGenerators_r, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega),
            pow_one]⟩
      · exact ⟨.sr 0, by
          dsimp [φ]; rw [dihedralHomOfGenerators_sr, ZMod.val_zero, pow_zero, mul_one]⟩
  have hfin_rng : Finite φ.range := Set.finite_range φ
  have hfin : Finite (dihedralSO3 m hm) := hrange_eq ▸ hfin_rng
  exact ⟨hfin, ⟨(MulEquiv.subgroupCongr hrange_eq.symm).trans
    (mulEquivRangeOfInjective φ hφ_inj).symm⟩⟩

private lemma not_mulEquiv_cyclic_of_noncomm {G : Subgroup SO3} {m : ℕ}
    {u v : G} (hcomm : u * v ≠ v * u) : IsEmpty (G ≃* Multiplicative (ZMod m)) :=
  ⟨fun φ => hcomm (φ.injective (by simp [mul_comm]))⟩

private lemma not_mulEquiv_dihedral_of_order_three_noncomm {G : Subgroup SO3} {m : ℕ}
    (hm : 2 ≤ m) {v w : G} (hv3 : v ^ 3 = 1) (hw3 : w ^ 3 = 1) (hcomm : v * w ≠ w * v) :
    IsEmpty (G ≃* DihedralGroup m) := by
  have : NeZero m := ⟨by omega⟩
  refine ⟨fun φ => hcomm (φ.injective ?_)⟩
  have hr : ∀ x : DihedralGroup m, x ^ 3 = 1 → ∃ i : ZMod m, x = .r i := by
    rintro (i | i) hx3
    · exact ⟨i, rfl⟩
    · exfalso
      have hsr3 : (DihedralGroup.sr i) ^ 3 = DihedralGroup.sr i := by
        calc (DihedralGroup.sr i) ^ 3 = (DihedralGroup.sr i * DihedralGroup.sr i) *
              DihedralGroup.sr i := by rw [pow_succ, sq]
          _ = DihedralGroup.sr i := by rw [DihedralGroup.sr_mul_self, one_mul]
      rw [hsr3] at hx3; cases hx3
  obtain ⟨iv, hiv⟩ := hr (φ v) (by rw [← map_pow, hv3, map_one])
  obtain ⟨iw, hiw⟩ := hr (φ w) (by rw [← map_pow, hw3, map_one])
  simp [hiv, hiw, DihedralGroup.r_mul_r, add_comm]

private lemma dot_mem_neg_one_zero_one {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ}
    (hsq : a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 = 1)
    (ha₀ : a₀ ∈ ({-1, 0, 1} : Set ℝ)) (ha₁ : a₁ ∈ ({-1, 0, 1} : Set ℝ))
    (ha₂ : a₂ ∈ ({-1, 0, 1} : Set ℝ))
    (hb₀ : b₀ ∈ ({-1, 0, 1} : Set ℝ)) (hb₁ : b₁ ∈ ({-1, 0, 1} : Set ℝ))
    (hb₂ : b₂ ∈ ({-1, 0, 1} : Set ℝ)) :
    a₀ * b₀ + a₁ * b₁ + a₂ * b₂ ∈ ({-1, 0, 1} : Set ℝ) := by
  have hneg : ∀ {x : ℝ}, x ∈ ({-1, 0, 1} : Set ℝ) → -x ∈ ({-1, 0, 1} : Set ℝ) := by
    rintro x (rfl | rfl | rfl) <;> norm_num
  have hsum_zero : ∀ {x y : ℝ}, x ^ 2 + y ^ 2 = 0 → x = 0 ∧ y = 0 := fun {x y} hxy =>
    ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg x, sq_nonneg y]),
     sq_eq_zero_iff.mp (by nlinarith [sq_nonneg x, sq_nonneg y])⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha₀ ha₁ ha₂
  rcases ha₀ with rfl | rfl | rfl
  · have ⟨ha1, ha2⟩ := hsum_zero (show a₁ ^ 2 + a₂ ^ 2 = 0 by linarith)
    rw [ha1, ha2]; simpa using hneg hb₀
  · rcases ha₁ with rfl | rfl | rfl
    · obtain rfl := sq_eq_zero_iff.mp (by linarith : a₂ ^ 2 = 0)
      simpa using hneg hb₁
    · have ha2 : a₂ ^ 2 = 1 := by linarith
      rcases ha₂ with rfl | rfl | rfl
      · simpa using hneg hb₂
      · norm_num at ha2
      · simpa using hb₂
    · obtain rfl := sq_eq_zero_iff.mp (by linarith : a₂ ^ 2 = 0)
      simpa using hb₁
  · have ⟨ha1, ha2⟩ := hsum_zero (show a₁ ^ 2 + a₂ ^ 2 = 0 by linarith)
    rw [ha1, ha2]; simpa using hb₀

private lemma sq_eq_one_of_pow_four_eq_one_alternating {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : Fintype.card α ≤ 5) (x : alternatingGroup α) (hx4 : x ^ 4 = 1) :
    x ^ 2 = 1 := by
  by_contra hx2
  let p : Equiv.Perm α := x.1
  have hp4 : p ^ 4 = 1 := congr_arg Subtype.val hx4
  have hp2 : p ^ 2 ≠ 1 := fun h => hx2 (Subtype.ext h)
  have hex : ∃ a : α, (p ^ 2) a ≠ a := by
    by_contra hall; push Not at hall; exact hp2 (Equiv.ext hall)
  obtain ⟨a, ha2⟩ := hex
  let b : α := p a
  let c : α := p b
  let d : α := p c
  have hc_eq : c = (p ^ 2) a := by simp [c, b, sq, Equiv.Perm.mul_apply]
  have hpd : p d = a := by
    have h4a : (p ^ 4) a = a := by rw [hp4]; rfl
    have h4eq : (p ^ 4) a = p d := by simp [d, c, b, pow_succ, Equiv.Perm.mul_apply]
    exact h4eq.symm.trans h4a
  have hc_ne_a : c ≠ a := hc_eq ▸ ha2
  have hb_ne_a : b ≠ a := fun hba => hc_ne_a (by simp [c, b, hba])
  have hc_ne_b : c ≠ b := fun hcb => hb_ne_a (p.injective hcb)
  have hd_ne_a : d ≠ a := fun hda => hb_ne_a (by calc b = p a := rfl
    _ = p d := by rw [hda]
    _ = a := hpd)
  have hd_ne_b : d ≠ b := fun hdb => hc_ne_a (by calc c = p b := rfl
    _ = p d := by rw [hdb]
    _ = a := hpd)
  have hd_ne_c : d ≠ c := fun hdc => hd_ne_a (by change p c = a; rw [← hdc]; exact hpd)
  let S : Finset α := {a, b, c, d}
  have hS_card : S.card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hd_ne_c.symm]
    · simp [hc_ne_b.symm, hd_ne_b.symm]
    · simp [hb_ne_a.symm, hc_ne_a.symm, hd_ne_a.symm]
  have hp_fix : ∀ y : α, y ∉ S → p y = y := fun y hyS => by
    have hcard_ins : (insert y S).card = 5 := by
      rw [Finset.card_insert_of_notMem hyS, hS_card]
    have huniv : insert y S = Finset.univ :=
      Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (hcard_ins ▸ hcard))
    have hpy_not : p y ∉ S := by
      simp only [S, Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h | h)
      · exact hyS (p.injective (h.trans hpd.symm) ▸ by simp [S])
      · exact hyS (p.injective h ▸ by simp [S])
      · exact hyS (p.injective h ▸ by simp [S])
      · exact hyS (p.injective h ▸ by simp [S])
    have hpy_mem : p y ∈ insert y S := huniv ▸ Finset.mem_univ (p y)
    exact (Finset.mem_insert.mp hpy_mem).resolve_right hpy_not
  have hp_eq : p = Equiv.swap a d * Equiv.swap a c * Equiv.swap a b := by
    ext z
    by_cases hza : z = a
    · subst hza
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hb_ne_a, hc_ne_b.symm,
        hd_ne_b.symm, b]
    · by_cases hzb : z = b
      · subst hzb
        simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hc_ne_a, hd_ne_c.symm, c]
      · by_cases hzc : z = c
        · subst hzc
          simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hc_ne_a, hc_ne_b, d]
        · by_cases hzd : z = d
          · subst hzd
            simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hd_ne_a, hd_ne_b,
              hd_ne_c, hpd]
          · have hzS : z ∉ S := by simp [S, hza, hzb, hzc, hzd]
            simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hza, hzb, hzc, hzd,
              hp_fix z hzS]
  have hsign : Equiv.Perm.sign p = -1 := by
    rw [hp_eq, map_mul, map_mul, Equiv.Perm.sign_swap hd_ne_a.symm,
      Equiv.Perm.sign_swap hc_ne_a.symm, Equiv.Perm.sign_swap hb_ne_a.symm]
    decide
  have hsign1 : Equiv.Perm.sign p = 1 := Equiv.Perm.mem_alternatingGroup.mp x.2
  exact absurd (hsign1.symm.trans hsign) (by decide)

/-- `octahedralSO3` is finite and isomorphic to `Equiv.Perm (Fin 4)`. -/
theorem octahedralSO3_finite_and_equiv :
    Finite octahedralSO3 ∧ Nonempty (octahedralSO3 ≃* Equiv.Perm (Fin 4)) := by
  let S_oct : Set SO3 := {A : SO3 | ∀ i j : Fin 3, A.1 i j ∈ ({-1, 0, 1} : Set ℝ)}
  have hS_fin : Set.Finite S_oct := by
    have hM_fin : Set.Finite
        {M : Matrix (Fin 3) (Fin 3) ℝ | ∀ i j, M i j ∈ ({-1, 0, 1} : Set ℝ)} :=
      (Set.Finite.pi fun _ : Fin 3 => Set.Finite.pi fun _ : Fin 3 =>
        Set.toFinite ({-1, 0, 1} : Set ℝ)).subset fun _ hM i _ j _ => hM i j
    exact (hM_fin.preimage Subtype.val_injective.injOn).subset fun _ h => h
  have hS_one : (1 : SO3) ∈ S_oct := fun i j => by fin_cases i <;> fin_cases j <;> simp
  have hS_inv : ∀ {A : SO3}, A ∈ S_oct → A⁻¹ ∈ S_oct := fun {A} hA i j => by
    rw [so3_inv_val, Matrix.transpose_apply]; exact hA j i
  have hS_mul : ∀ {A B : SO3}, A ∈ S_oct → B ∈ S_oct → A * B ∈ S_oct := fun {A B} hA hB i j => by
    have hrow : (A.1 i 0) ^ 2 + (A.1 i 1) ^ 2 + (A.1 i 2) ^ 2 = 1 := by
      have hmul : A.1 * A.1ᵀ = 1 := mul_eq_one_comm.mp (so3_mul_transpose A)
      have hii := congr_arg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i i) hmul
      simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using hii
    simpa [Matrix.mul_apply, Fin.sum_univ_three, add_assoc] using
      dot_mem_neg_one_zero_one hrow (hA i 0) (hA i 1) (hA i 2) (hB 0 j) (hB 1 j) (hB 2 j)
  let H_oct : Subgroup SO3 :=
    { carrier := S_oct, one_mem' := hS_one, mul_mem' := hS_mul, inv_mem' := hS_inv }
  have hle_oct : octahedralSO3 ≤ H_oct := by
    rw [octahedralSO3_eq, Subgroup.closure_le]
    intro x hx i j; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · rw [octRotZ_val]; fin_cases i <;> fin_cases j <;> simp
    · rw [octCycle_val]; fin_cases i <;> fin_cases j <;> simp
  have hfin : Finite octahedralSO3 :=
    @Finite.Set.subset _ S_oct octahedralSO3 hS_fin hle_oct
  obtain ⟨h4, h2, h3, h1, _, _, hnc, _, hnc3⟩ := oct_gens_props
  let u : octahedralSO3 := ⟨octRotZ, Subgroup.subset_closure (by simp)⟩
  let v : octahedralSO3 := ⟨octCycle, Subgroup.subset_closure (by simp)⟩
  let fz : octahedralSO3 := u ^ 2
  have hu4 : u ^ 4 = 1 := Subtype.ext h4
  have hv3 : v ^ 3 = 1 := Subtype.ext h3
  have hu_ord : orderOf u = 4 := by
    have hdvd4 : orderOf u ∣ 4 := orderOf_dvd_iff_pow_eq_one.mpr hu4
    have hle4 : orderOf u ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd4
    interval_cases h : orderOf u
    · rw [orderOf_eq_zero_iff] at h
      exact absurd (isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by norm_num, hu4⟩) h
    · rw [orderOf_eq_one_iff] at h
      have hu1 : u ^ 2 = 1 := by rw [h, one_pow]
      exact absurd (congr_arg Subtype.val hu1) h2
    · have hp := h ▸ pow_orderOf_eq_one u; exact absurd (congr_arg Subtype.val hp) h2
    · omega
    · rfl
  have hv_ord : orderOf v = 3 :=
    orderOf_eq_prime_of_pow_eq_one Nat.prime_three hv3 fun h => h1 (congr_arg Subtype.val h)
  obtain ⟨t, _, ⟨φ⟩⟩ := so3_finite_subgroup_classification octahedralSO3
  have hcard_eq : Nat.card octahedralSO3 = t.order :=
    (Nat.card_congr φ.toEquiv).trans (SO3FiniteType.nat_card_carrier t)
  have h12_dvd : 12 ∣ t.order := hcard_eq ▸
    (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide)
      (hu_ord ▸ orderOf_dvd_natCard u) (hv_ord ▸ orderOf_dvd_natCard v))
  refine ⟨hfin, ?_⟩
  cases t with
  | cyclic m hm =>
    exact False.elim ((not_mulEquiv_cyclic_of_noncomm (u := u) (v := v)
      (fun h => hnc (congr_arg Subtype.val h))).false φ)
  | dihedralOdd m hm _ | dihedralEven m hm _ =>
    exact False.elim ((not_mulEquiv_dihedral_of_order_three_noncomm (by omega)
      (v := v) (w := fz * v * fz⁻¹) hv3
      (by rw [conj_pow, hv3]; simp)
      (fun h => hnc3 (congr_arg Subtype.val h))).false φ)
  | tetrahedral =>
    exfalso
    have hno4 := sq_eq_one_of_pow_four_eq_one_alternating (α := Fin 4) (by simp)
    have h4' : (φ u) ^ 4 = 1 := by rw [← map_pow, hu4, map_one]
    have hu2 : u ^ 2 = 1 :=
      φ.injective ((map_pow φ u 2).trans ((hno4 (φ u) h4').trans (map_one φ).symm))
    exact h2 (congr_arg Subtype.val hu2)
  | octahedral => exact ⟨φ⟩
  | icosahedral =>
    exfalso
    have hno4 := sq_eq_one_of_pow_four_eq_one_alternating (α := Fin 5) (by simp)
    have h4' : (φ u) ^ 4 = 1 := by rw [← map_pow, hu4, map_one]
    have hu2 : u ^ 2 = 1 :=
      φ.injective ((map_pow φ u 2).trans ((hno4 (φ u) h4').trans (map_one φ).symm))
    exact h2 (congr_arg Subtype.val hu2)

/-- `tetrahedralSO3` is finite and isomorphic to `alternatingGroup (Fin 4)`. -/
theorem tetrahedralSO3_finite_and_equiv :
    Finite tetrahedralSO3 ∧ Nonempty (tetrahedralSO3 ≃* alternatingGroup (Fin 4)) := by
  have hle : tetrahedralSO3 ≤ octahedralSO3 := by
    rw [tetrahedralSO3_eq, Subgroup.closure_le]
    intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact octahedralSO3.pow_mem (Subgroup.subset_closure (by simp)) 2
    · exact Subgroup.subset_closure (by simp)
  have ⟨hoct_fin, ⟨φ_oct⟩⟩ := octahedralSO3_finite_and_equiv
  have hfin : Finite tetrahedralSO3 :=
    @Finite.of_injective _ _ hoct_fin (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)
  obtain ⟨_, h2, h3, h1, hf2, hf1, _, hnc_fc, hnc3⟩ := oct_gens_props
  let fz : tetrahedralSO3 := ⟨octFlipZ, Subgroup.subset_closure (by simp)⟩
  let v : tetrahedralSO3 := ⟨octCycle, Subgroup.subset_closure (by simp)⟩
  have hv3 : v ^ 3 = 1 := Subtype.ext h3
  have hnot_octRotZ : octRotZ ∉ tetrahedralSO3 := by
    intro hmem
    let P : SO3 → Prop := fun A =>
      (∑ j : Fin 3, A.1 0 j) * (∑ j : Fin 3, A.1 1 j) * (∑ j : Fin 3, A.1 2 j) = 1
    have hP_flip : ∀ {A : SO3}, P A → P (octFlipZ * A) := fun {A} hA => by
      have hrows : (∑ j : Fin 3, (octFlipZ.1 * A.1) 0 j) = -(∑ j : Fin 3, A.1 0 j) ∧
          (∑ j : Fin 3, (octFlipZ.1 * A.1) 1 j) = -(∑ j : Fin 3, A.1 1 j) ∧
          (∑ j : Fin 3, (octFlipZ.1 * A.1) 2 j) = (∑ j : Fin 3, A.1 2 j) := by
        refine ⟨?_, ?_, ?_⟩ <;>
          simp [octFlipZ_val, Matrix.mul_apply, Fin.sum_univ_three]
      dsimp [P] at hA ⊢
      change ((∑ j, (octFlipZ.1 * A.1) 0 j) * (∑ j, (octFlipZ.1 * A.1) 1 j)) *
        (∑ j, (octFlipZ.1 * A.1) 2 j) = 1
      rw [hrows.1, hrows.2.1, hrows.2.2]; linarith
    have hP_cyc : ∀ {A : SO3}, P A → P (octCycle * A) := fun {A} hA => by
      have hrows : (∑ j : Fin 3, (octCycle.1 * A.1) 0 j) = (∑ j : Fin 3, A.1 2 j) ∧
          (∑ j : Fin 3, (octCycle.1 * A.1) 1 j) = (∑ j : Fin 3, A.1 0 j) ∧
          (∑ j : Fin 3, (octCycle.1 * A.1) 2 j) = (∑ j : Fin 3, A.1 1 j) := by
        refine ⟨?_, ?_, ?_⟩ <;>
          simp [octCycle_val, Matrix.mul_apply, Fin.sum_univ_three]
      dsimp [P] at hA ⊢
      change ((∑ j, (octCycle.1 * A.1) 0 j) * (∑ j, (octCycle.1 * A.1) 1 j)) *
        (∑ j, (octCycle.1 * A.1) 2 j) = 1
      rw [hrows.1, hrows.2.1, hrows.2.2]; linarith
    have hP_all : ∀ B ∈ tetrahedralSO3, ∀ A : SO3, P A ↔ P (B * A) := fun B hB =>
      Subgroup.closure_induction (p := fun B _ => ∀ A : SO3, P A ↔ P (B * A))
        (fun x hx A => by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
          rcases hx with rfl | rfl
          · exact ⟨hP_flip, fun h => by
              have := hP_flip h
              rwa [← mul_assoc, show octFlipZ * octFlipZ = 1 by simpa [sq] using hf2,
                one_mul] at this⟩
          · exact ⟨hP_cyc, fun h => by
              have := hP_cyc (hP_cyc h)
              rwa [← mul_assoc, ← mul_assoc,
                show octCycle * octCycle * octCycle = 1 by simpa [pow_succ, sq] using h3,
                one_mul] at this⟩)
        (fun A => by simp)
        (fun x y _ _ hx hy A => by rw [mul_assoc]; exact (hy A).trans (hx (y * A)))
        (fun x _ hx A => by simpa [← mul_assoc] using (hx (x⁻¹ * A)).symm) hB
    have hP_rot : P octRotZ := by
      simpa using (hP_all octRotZ hmem 1).mp (by simp [P, Fin.sum_univ_three])
    simp [P, octRotZ_val, Fin.sum_univ_three] at hP_rot
    norm_num at hP_rot
  have hlt_card : Nat.card tetrahedralSO3 < 24 := by
    have hne_top : tetrahedralSO3.subgroupOf octahedralSO3 ≠ ⊤ := fun htop =>
      hnot_octRotZ (Subgroup.mem_subgroupOf.mp
        (htop ▸ (trivial : (⟨octRotZ, Subgroup.subset_closure (by simp)⟩ : octahedralSO3) ∈ ⊤)))
    have hlt := Subgroup.card_lt_of_lt (lt_of_le_of_ne le_top hne_top)
    rw [Subgroup.card_top] at hlt
    have hsub_card :
        Nat.card (tetrahedralSO3.subgroupOf octahedralSO3) = Nat.card tetrahedralSO3 :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv
    have hoct_card : Nat.card octahedralSO3 = 24 :=
      (Nat.card_congr φ_oct.toEquiv).trans (SO3FiniteType.nat_card_carrier .octahedral)
    omega
  obtain ⟨t, _, ⟨φ⟩⟩ := so3_finite_subgroup_classification tetrahedralSO3
  have hcard_eq : Nat.card tetrahedralSO3 = t.order :=
    (Nat.card_congr φ.toEquiv).trans (SO3FiniteType.nat_card_carrier t)
  refine ⟨hfin, ?_⟩
  cases t with
  | cyclic m hm =>
    exact False.elim ((not_mulEquiv_cyclic_of_noncomm (u := fz) (v := v)
      (fun h => hnc_fc (congr_arg Subtype.val h))).false φ)
  | dihedralOdd m hm _ | dihedralEven m hm _ =>
    exact False.elim ((not_mulEquiv_dihedral_of_order_three_noncomm (by omega)
      (v := v) (w := fz * v * fz⁻¹) hv3
      (by rw [conj_pow, hv3]; simp)
      (fun h => hnc3 (congr_arg Subtype.val h))).false φ)
  | tetrahedral => exact ⟨φ⟩
  | octahedral => have : Nat.card tetrahedralSO3 = 24 := hcard_eq; omega
  | icosahedral => have : Nat.card tetrahedralSO3 = 60 := hcard_eq; omega

private abbrev ZPhi := ℤ × ℤ
private def zPhiAdd (x y : ZPhi) : ZPhi := (x.1 + y.1, x.2 + y.2)
private def zPhiMul (x y : ZPhi) : ZPhi :=
  (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1 + x.2 * y.2)
private noncomputable def evalZPhi (x : ZPhi) : ℝ := (x.1 : ℝ) + (x.2 : ℝ) * icoPhi

private lemma evalZPhi_add (x y : ZPhi) : evalZPhi (zPhiAdd x y) = evalZPhi x + evalZPhi y := by
  simp [evalZPhi, zPhiAdd]; ring

private lemma evalZPhi_mul (x y : ZPhi) : evalZPhi (zPhiMul x y) = evalZPhi x * evalZPhi y := by
  simp only [evalZPhi, zPhiMul, Int.cast_add, Int.cast_mul]
  linear_combination -((x.2 : ℝ) * (y.2 : ℝ)) * icoPhi_sq

private abbrev VecZPhi := ZPhi × ZPhi × ZPhi
private def scale2V (v : VecZPhi) : VecZPhi :=
  ((2 * v.1.1, 2 * v.1.2), (2 * v.2.1.1, 2 * v.2.1.2), (2 * v.2.2.1, 2 * v.2.2.2))
private def dotZPhi (r v : VecZPhi) : ZPhi :=
  zPhiAdd (zPhiAdd (zPhiMul r.1 v.1) (zPhiMul r.2.1 v.2.1)) (zPhiMul r.2.2 v.2.2)
private def matVecZPhi (M : VecZPhi × VecZPhi × VecZPhi) (v : VecZPhi) : VecZPhi :=
  (dotZPhi M.1 v, dotZPhi M.2.1 v, dotZPhi M.2.2 v)

private def icoV30 : List VecZPhi :=
  let z : ZPhi := (0, 0); let p2 : ZPhi := (2, 0); let m2 : ZPhi := (-2, 0)
  [(p2, z, z), (m2, z, z), (z, p2, z), (z, m2, z), (z, z, p2), (z, z, m2)] ++
    ([1, -1].flatMap fun s0 => [1, -1].flatMap fun s1 => [1, -1].flatMap fun s2 =>
      let a : ZPhi := (s0, 0); let b : ZPhi := (0, s1); let c : ZPhi := (s2, -s2)
      [(a, b, c), (b, c, a), (c, a, b)])

private def isIcoAxis (x y z : ZPhi) : Bool :=
  (x.2 == 0 && (x.1 == 2 || x.1 == -2)) &&
    (y.1 == 0 && y.2 == 0) && (z.1 == 0 && z.2 == 0)

private def isIcoPerm (x y z : ZPhi) : Bool :=
  (x.2 == 0 && (x.1 == 1 || x.1 == -1)) &&
    (y.1 == 0 && (y.2 == 1 || y.2 == -1)) &&
    ((z.1 == 1 && z.2 == -1) || (z.1 == -1 && z.2 == 1))

private def inIcoV30 (v : VecZPhi) : Bool :=
  isIcoAxis v.1 v.2.1 v.2.2 || isIcoAxis v.2.1 v.2.2 v.1 || isIcoAxis v.2.2 v.1 v.2.1 ||
    isIcoPerm v.1 v.2.1 v.2.2 || isIcoPerm v.2.1 v.2.2 v.1 || isIcoPerm v.2.2 v.1 v.2.1

private def isEvenV (v : VecZPhi) : Bool :=
  v.1.1 % 2 == 0 && v.1.2 % 2 == 0 &&
    v.2.1.1 % 2 == 0 && v.2.1.2 % 2 == 0 &&
    v.2.2.1 % 2 == 0 && v.2.2.2 % 2 == 0

private def halfV (v : VecZPhi) : VecZPhi :=
  ((v.1.1 / 2, v.1.2 / 2), (v.2.1.1 / 2, v.2.1.2 / 2), (v.2.2.1 / 2, v.2.2.2 / 2))

private lemma scale2V_halfV {u : VecZPhi} (hu : isEvenV u = true) : scale2V (halfV u) = u := by
  rcases u with ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩
  simp only [isEvenV, Bool.and_eq_true, beq_iff_eq] at hu
  simp only [scale2V, halfV]; ext <;> dsimp <;> omega

private lemma isIcoPerm_exists {x y z : ZPhi} (hp : isIcoPerm x y z = true) :
    ∃ s0 : ℤ, (s0 = 1 ∨ s0 = -1) ∧ ∃ s1 : ℤ, (s1 = 1 ∨ s1 = -1) ∧
      ∃ s2 : ℤ, (s2 = 1 ∨ s2 = -1) ∧ x = (s0, 0) ∧ y = (0, s1) ∧ z = (s2, -s2) := by
  rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩; rcases z with ⟨z1, z2⟩
  simp only [isIcoPerm, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hp
  rcases hp with ⟨⟨⟨rfl, hx1⟩, ⟨rfl, hy2⟩⟩, hz⟩
  refine ⟨x1, hx1, y2, hy2, z1, ?_, rfl, rfl, ?_⟩
  · rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

private lemma mem_icoV30_of_inIcoV30 {v : VecZPhi} (hv : inIcoV30 v = true) : v ∈ icoV30 := by
  rcases v with ⟨x, y, z⟩
  simp only [inIcoV30, Bool.or_eq_true] at hv
  rcases hv with ((((h | h) | h) | h) | h) | h
  · rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩; rcases z with ⟨z1, z2⟩
    simp only [isIcoAxis, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨rfl, rfl | rfl⟩, ⟨rfl, rfl⟩⟩, ⟨rfl, rfl⟩⟩ <;> simp [icoV30]
  · rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩; rcases z with ⟨z1, z2⟩
    simp only [isIcoAxis, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨rfl, rfl | rfl⟩, ⟨rfl, rfl⟩⟩, ⟨rfl, rfl⟩⟩ <;> simp [icoV30]
  · rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩; rcases z with ⟨z1, z2⟩
    simp only [isIcoAxis, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨rfl, rfl | rfl⟩, ⟨rfl, rfl⟩⟩, ⟨rfl, rfl⟩⟩ <;> simp [icoV30]
  · obtain ⟨s0, hs0, s1, hs1, s2, hs2, rfl, rfl, rfl⟩ := isIcoPerm_exists h
    simp only [icoV30, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false]
    right; exact ⟨s0, hs0, s1, hs1, s2, hs2, by simp⟩
  · obtain ⟨s0, hs0, s1, hs1, s2, hs2, rfl, rfl, rfl⟩ := isIcoPerm_exists h
    simp only [icoV30, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false]
    right; exact ⟨s0, hs0, s1, hs1, s2, hs2, by simp⟩
  · obtain ⟨s0, hs0, s1, hs1, s2, hs2, rfl, rfl, rfl⟩ := isIcoPerm_exists h
    simp only [icoV30, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false]
    right; exact ⟨s0, hs0, s1, hs1, s2, hs2, by simp⟩

private noncomputable def evalVecZPhi (v : VecZPhi) : Fin 3 → ℝ :=
  ![evalZPhi v.1 / 2, evalZPhi v.2.1 / 2, evalZPhi v.2.2 / 2]

private def icoMatFz : VecZPhi × VecZPhi × VecZPhi :=
  (((-1, 0), (0, 0), (0, 0)), ((0, 0), (-1, 0), (0, 0)), ((0, 0), (0, 0), (1, 0)))

private def icoMat2R3 : VecZPhi × VecZPhi × VecZPhi :=
  (((-1, 0), (0, 1), (1, -1)), ((0, -1), (1, -1), (1, 0)), ((-1, 1), (1, 0), (0, 1)))

private def icoMat2R3T : VecZPhi × VecZPhi × VecZPhi :=
  (((-1, 0), (0, -1), (-1, 1)), ((0, 1), (1, -1), (1, 0)), ((1, -1), (1, 0), (0, 1)))

private lemma ico_closed_bool : icoV30.all (fun v =>
    inIcoV30 (matVecZPhi icoMatFz v) &&
    isEvenV (matVecZPhi icoMat2R3 v) && inIcoV30 (halfV (matVecZPhi icoMat2R3 v)) &&
    isEvenV (matVecZPhi icoMat2R3T v) && inIcoV30 (halfV (matVecZPhi icoMat2R3T v))) = true := by
  decide

/-- `icosahedralSO3` is finite and isomorphic to `alternatingGroup (Fin 5)`. -/
theorem icosahedralSO3_finite_and_equiv :
    Finite icosahedralSO3 ∧ Nonempty (icosahedralSO3 ≃* alternatingGroup (Fin 5)) := by
  let matFz := icoMatFz
  let mat2R3 := icoMat2R3
  let mat2R3T := icoMat2R3T
  have hdec : ∀ v ∈ icoV30, matVecZPhi matFz v ∈ icoV30 ∧
      (∃ w ∈ icoV30, matVecZPhi mat2R3 v = scale2V w) ∧
      (∃ w ∈ icoV30, matVecZPhi mat2R3T v = scale2V w) := fun v hv => by
    have h1 := List.all_eq_true.mp ico_closed_bool v hv
    simp only [Bool.and_eq_true] at h1
    exact ⟨mem_icoV30_of_inIcoV30 h1.1.1.1.1,
      ⟨_, mem_icoV30_of_inIcoV30 h1.1.1.2, (scale2V_halfV h1.1.1.1.2).symm⟩,
      ⟨_, mem_icoV30_of_inIcoV30 h1.2, (scale2V_halfV h1.1.2).symm⟩⟩
  have heval_s2 : ∀ (w : VecZPhi), evalVecZPhi (scale2V w) = (2 : ℝ) • evalVecZPhi w :=
    fun w => by ext i; fin_cases i <;> simp [evalVecZPhi, scale2V, evalZPhi] <;> ring
  have hact_Fz : ∀ v : VecZPhi,
      octFlipZ.1 *ᵥ evalVecZPhi v = evalVecZPhi (matVecZPhi matFz v) := fun v => by
    ext i; fin_cases i <;> simp [octFlipZ_val, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, evalVecZPhi, matVecZPhi, matFz, icoMatFz, dotZPhi, zPhiAdd, zPhiMul,
      evalZPhi] <;> ring
  have hpsi : icoPsi = 1 - icoPhi := by rw [icoPhi_eq, icoPsi_eq]; ring
  have hact_R3 : ∀ v w : VecZPhi, matVecZPhi mat2R3 v = scale2V w →
      icoRot3.1 *ᵥ evalVecZPhi v = evalVecZPhi w := fun v w hw => by
    have hev := congr_arg evalVecZPhi hw; rw [heval_s2] at hev
    ext i; have hi := congr_fun hev i
    fin_cases i <;>
      · simp [evalVecZPhi, matVecZPhi, mat2R3, icoMat2R3, dotZPhi, evalZPhi_add, evalZPhi_mul,
          icoRot3_val, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hpsi] at hi ⊢
        simp only [evalZPhi] at hi ⊢
        ring_nf at hi ⊢; linarith
  have hact_R3T : ∀ v w : VecZPhi, matVecZPhi mat2R3T v = scale2V w →
      icoRot3.1ᵀ *ᵥ evalVecZPhi v = evalVecZPhi w := fun v w hw => by
    have hev := congr_arg evalVecZPhi hw; rw [heval_s2] at hev
    ext i; have hi := congr_fun hev i
    fin_cases i <;>
      · simp [evalVecZPhi, matVecZPhi, mat2R3T, icoMat2R3T, dotZPhi, evalZPhi_add, evalZPhi_mul,
          icoRot3_val, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hpsi] at hi ⊢
        simp only [evalZPhi] at hi ⊢
        ring_nf at hi ⊢; linarith
  let Vset : Set (Fin 3 → ℝ) := evalVecZPhi '' {v : VecZPhi | v ∈ icoV30}
  have hVset_fin : Set.Finite Vset := (List.finite_toSet icoV30).image evalVecZPhi
  have hVset_inv : ∀ g ∈ icosahedralSO3, ∀ u ∈ Vset, g.1 *ᵥ u ∈ Vset := fun g hg =>
    (Subgroup.closure_induction
      (p := fun g _ =>
        (∀ u ∈ Vset, g.1 *ᵥ u ∈ Vset) ∧ (∀ u ∈ Vset, (g⁻¹).1 *ᵥ u ∈ Vset))
      (fun x hx => by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl
        · have hfinv : octFlipZ⁻¹ = octFlipZ :=
            inv_eq_of_mul_eq_one_right (by simpa [sq] using oct_gens_props.2.2.2.2.1)
          refine ⟨fun u ⟨v, hv, heq⟩ => ?_, fun u ⟨v, hv, heq⟩ => ?_⟩
          · subst heq; exact ⟨_, (hdec v hv).1, (hact_Fz v).symm⟩
          · subst heq; rw [hfinv]; exact ⟨_, (hdec v hv).1, (hact_Fz v).symm⟩
        · refine ⟨fun u ⟨v, hv, heq⟩ => ?_, fun u ⟨v, hv, heq⟩ => ?_⟩
          · subst heq; obtain ⟨w, hw, heq'⟩ := (hdec v hv).2.1
            exact ⟨w, hw, (hact_R3 v w heq').symm⟩
          · subst heq; rw [so3_inv_val]; obtain ⟨w, hw, heq'⟩ := (hdec v hv).2.2
            exact ⟨w, hw, (hact_R3T v w heq').symm⟩)
      ⟨fun u hu => by simpa using hu, fun u hu => by simpa using hu⟩
      (fun x y _ _ hx hy =>
        ⟨fun u hu => by
          rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec]; exact hx.1 _ (hy.1 u hu),
         fun u hu => by
          rw [mul_inv_rev, Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
          exact hy.2 _ (hx.2 u hu)⟩)
      (fun x _ hx => ⟨hx.2, by simpa using hx.1⟩) hg).1
  have hfin : Finite icosahedralSO3 := by
    have hv0 : ((2, 0), (0, 0), (0, 0)) ∈ icoV30 := by decide
    have hv1 : ((0, 0), (2, 0), (0, 0)) ∈ icoV30 := by decide
    have hv2 : ((0, 0), (0, 0), (2, 0)) ∈ icoV30 := by decide
    have he0 : evalVecZPhi ((2, 0), (0, 0), (0, 0)) = ![1, 0, 0] := by
      ext i; fin_cases i <;> simp [evalVecZPhi, evalZPhi]
    have he1 : evalVecZPhi ((0, 0), (2, 0), (0, 0)) = ![0, 1, 0] := by
      ext i; fin_cases i <;> simp [evalVecZPhi, evalZPhi]
    have he2 : evalVecZPhi ((0, 0), (0, 0), (2, 0)) = ![0, 0, 1] := by
      ext i; fin_cases i <;> simp [evalVecZPhi, evalZPhi]
    have _ : Fintype Vset := hVset_fin.fintype
    let emb : icosahedralSO3 → Vset × Vset × Vset := fun g =>
      (⟨g.1 *ᵥ ![1, 0, 0], hVset_inv g.1 g.2 _ ⟨_, hv0, he0⟩⟩,
       ⟨g.1 *ᵥ ![0, 1, 0], hVset_inv g.1 g.2 _ ⟨_, hv1, he1⟩⟩,
       ⟨g.1 *ᵥ ![0, 0, 1], hVset_inv g.1 g.2 _ ⟨_, hv2, he2⟩⟩)
    refine Finite.of_injective emb fun g₁ g₂ heq => Subtype.ext (Subtype.ext ?_)
    have c0 := congr_arg (fun t => t.1.1) heq; have c1 := congr_arg (fun t => t.2.1.1) heq
    have c2 := congr_arg (fun t => t.2.2.1) heq
    ext i j; fin_cases j
    · simpa [emb, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun c0 i
    · simpa [emb, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun c1 i
    · simpa [emb, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun c2 i
  have hr3_cube : icoRot3 ^ 3 = 1 := icoRot3_cube
  have hr3_ne1 : icoRot3 ≠ 1 := fun h => by
    have h00 := congr_arg (fun A : SO3 => A.1 0 0) h
    simp [icoRot3_val] at h00; norm_num at h00
  have hfr_five : (octFlipZ * icoRot3) ^ 5 = 1 := octFlipZ_mul_icoRot3_pow5
  have hfr_ne1 : octFlipZ * icoRot3 ≠ 1 := fun h => by
    have h00 := congr_arg (fun A : SO3 => A.1 0 0) h
    simp [octFlipZ_val, icoRot3_val, Matrix.mul_apply, Fin.sum_univ_three] at h00
    norm_num at h00
  have hnc : octFlipZ * icoRot3 ≠ icoRot3 * octFlipZ := ico_noncomm
  have hnc3 : icoRot3 * (octFlipZ * icoRot3 * octFlipZ⁻¹) ≠
      (octFlipZ * icoRot3 * octFlipZ⁻¹) * icoRot3 := ico_noncomm_conj
  let fz : icosahedralSO3 := ⟨octFlipZ, Subgroup.subset_closure (by simp)⟩
  let r3 : icosahedralSO3 := ⟨icoRot3, Subgroup.subset_closure (by simp)⟩
  have hfz_ord : orderOf fz = 2 := orderOf_eq_prime_of_pow_eq_one Nat.prime_two
    (Subtype.ext oct_gens_props.2.2.2.2.1)
    fun h => oct_gens_props.2.2.2.2.2.1 (congr_arg Subtype.val h)
  have hr3_ord : orderOf r3 = 3 := orderOf_eq_prime_of_pow_eq_one Nat.prime_three
    (Subtype.ext hr3_cube) fun h => hr3_ne1 (congr_arg Subtype.val h)
  have hfr_ord : orderOf (fz * r3) = 5 := orderOf_eq_prime_of_pow_eq_one Nat.prime_five
    (Subtype.ext hfr_five) fun h => hfr_ne1 (congr_arg Subtype.val h)
  obtain ⟨t, _, ⟨φ⟩⟩ := so3_finite_subgroup_classification icosahedralSO3
  have hcard_eq : Nat.card icosahedralSO3 = t.order :=
    (Nat.card_congr φ.toEquiv).trans (SO3FiniteType.nat_card_carrier t)
  have h6_dvd : 6 ∣ t.order := hcard_eq ▸
    (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide)
      (hfz_ord ▸ orderOf_dvd_natCard fz) (hr3_ord ▸ orderOf_dvd_natCard r3))
  have h30_dvd : 30 ∣ t.order := hcard_eq ▸
    (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) (hcard_eq ▸ h6_dvd)
      (hfr_ord ▸ orderOf_dvd_natCard (fz * r3)))
  refine ⟨hfin, ?_⟩
  cases t with
  | cyclic m hm =>
    exact False.elim ((not_mulEquiv_cyclic_of_noncomm (u := fz) (v := r3)
      (fun h => hnc (congr_arg Subtype.val h))).false φ)
  | dihedralOdd m hm _ | dihedralEven m hm _ =>
    exact False.elim ((not_mulEquiv_dihedral_of_order_three_noncomm (by omega)
      (v := r3) (w := fz * r3 * fz⁻¹) (Subtype.ext hr3_cube)
      (by rw [conj_pow, (Subtype.ext hr3_cube : r3 ^ 3 = 1)]; simp)
      (fun h => hnc3 (congr_arg Subtype.val h))).false φ)
  | tetrahedral => have : 30 ∣ 12 := h30_dvd; omega
  | octahedral => have : 30 ∣ 24 := h30_dvd; omega
  | icosahedral => exact ⟨φ⟩

/-- Every canonical subgroup `t.subgroup` is finite and isomorphic to `t.Carrier`. -/
theorem SO3FiniteType.subgroup_finite_and_equiv (t : SO3FiniteType) :
    Finite t.subgroup ∧ Nonempty (t.subgroup ≃* t.Carrier) := by
  cases t with
  | cyclic m hm => exact cyclicSO3_finite_and_equiv m hm
  | dihedralOdd m hm _ => exact dihedralSO3_finite_and_equiv m (by omega)
  | dihedralEven m hm _ => exact dihedralSO3_finite_and_equiv m hm
  | tetrahedral => exact tetrahedralSO3_finite_and_equiv
  | octahedral => exact octahedralSO3_finite_and_equiv
  | icosahedral => exact icosahedralSO3_finite_and_equiv

/-- Every isomorphism class `t : SO3FiniteType` is realized by an explicit finite subgroup of
$\mathrm{SO}_3(\mathbb{R})$. -/
theorem exists_so3_subgroup_of_type (t : SO3FiniteType) :
    ∃ (G : Subgroup SO3) (_ : Finite G), Nonempty (G ≃* t.Carrier) :=
  let ⟨hfin, heq⟩ := t.subgroup_finite_and_equiv
  ⟨t.subgroup, hfin, heq⟩

end Papers.arxiv_2305_00722
