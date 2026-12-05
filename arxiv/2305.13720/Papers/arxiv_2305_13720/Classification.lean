module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. N. Arzikulov, I. A. Karimjanov, S. M.
   Umrzaqov, "Local and 2-local automorphisms of finite-dimensional nilpotent associative
   algebras", arXiv:2305.13720, https://arxiv.org/abs/2305.13720. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Abel
public import Papers.arxiv_2305_13720.Defs

/-! # Classification of Null-Filiform and Filiform Associative Algebras (`arXiv:2305.13720v1`, §1)

This module formalizes Section 1 ("Preliminaries") of `arXiv:2305.13720v1`: power filtration
properties, Theorem 1.1 (`nullFiliform_nonUnitalAlgEquiv_mu0`), pairwise
non-isomorphism of $\mu_{1,1}, \mu_{1,2}, \mu_{1,3}, \mu_{1,4}$, and Theorem 1.2
(`filiform_classification`). -/

public section
namespace Papers.arxiv_2305_13720
section PowerFiltration
variable {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]
/-- Submodule multiplication $U \cdot V$ is associative in a non-unital associative `R`-algebra. -/
theorem submoduleMul_assoc (U V W : Submodule R A) :
    submoduleMul R A (submoduleMul R A U V) W = submoduleMul R A U (submoduleMul R A V W) := by
  refine le_antisymm (submoduleMul_le fun x hx w hw ↦ ?_) (submoduleMul_le fun u hu x hx ↦ ?_)
  · rw [submoduleMul_def] at hx; induction hx using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨u, hu, v, hv, rfl⟩; rw [mul_assoc]
      exact mul_mem_submoduleMul hu (mul_mem_submoduleMul hv hw)
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add _ _ _ _ ih₁ ih₂ => rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂
    | smul r _ _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ih
  · rw [submoduleMul_def] at hx; induction hx using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨v, hv, w, hw, rfl⟩; rw [← mul_assoc]
      exact mul_mem_submoduleMul (mul_mem_submoduleMul hu hv) hw
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ ih₁ ih₂ => rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
    | smul r _ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ih
omit [IsScalarTower R A A] [SMulCommClass R A A] in
theorem submoduleMul_algPow_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    submoduleMul R A (algPow R A a) (algPow R A b) ≤ algPow R A (a + b) := by
  obtain ⟨i, hi⟩ : ∃ i : ℕ, a + b = i + 2 := ⟨a + b - 2, by omega⟩
  rw [hi, algPow_succ_succ R A i, ← show (i + 1) - a + 1 = b by omega]
  exact Finset.le_sup (f := fun k ↦
    submoduleMul R A (algPow R A k) (algPow R A ((i + 1) - k + 1))) (by rw [Finset.mem_Icc]; omega)
theorem algPow_succ_eq_top_mul {i : ℕ} (hi : 1 ≤ i) :
    algPow R A (i + 1) = submoduleMul R A ⊤ (algPow R A i) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases eq_or_lt_of_le hi with rfl | hgt
    · rw [algPow_succ_succ R A 0]; simp [algPow_one]
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, i = m + 1 := ⟨i - 1, by omega⟩
      refine le_antisymm ?_ (by
        rw [← algPow_one R A, Nat.add_comm (m + 1) 1]
        exact submoduleMul_algPow_le le_rfl (by omega))
      rw [algPow_succ_succ R A m, Finset.sup_le_iff]; intro k hk; rw [Finset.mem_Icc] at hk
      rcases eq_or_lt_of_le hk.1 with rfl | hk_gt
      · simp [algPow_one]
      · have hk1 : 1 ≤ k - 1 := by omega
        have hsub : 1 ≤ (m + 1) - k + 1 := by omega
        calc submoduleMul R A (algPow R A k) (algPow R A ((m + 1) - k + 1))
            = submoduleMul R A (submoduleMul R A ⊤ (algPow R A (k - 1)))
                (algPow R A ((m + 1) - k + 1)) := by
              rw [← ih (k - 1) (by omega) hk1, show k - 1 + 1 = k by omega]
          _ = submoduleMul R A ⊤
                (submoduleMul R A (algPow R A (k - 1)) (algPow R A ((m + 1) - k + 1))) :=
              submoduleMul_assoc _ _ _
          _ ≤ submoduleMul R A ⊤ (algPow R A ((k - 1) + ((m + 1) - k + 1))) :=
              submoduleMul_mono le_rfl (submoduleMul_algPow_le hk1 hsub)
          _ = submoduleMul R A ⊤ (algPow R A (m + 1)) := by
              rw [show (k - 1) + ((m + 1) - k + 1) = m + 1 by omega]
/-- In an associative `R`-algebra, $\mathcal{A}^a \cdot \mathcal{A}^b = \mathcal{A}^{a+b}$ for
$a, b \ge 1$. -/
theorem algPow_add {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    submoduleMul R A (algPow R A a) (algPow R A b) = algPow R A (a + b) := by
  induction a, ha using Nat.le_induction with
  | base => rw [algPow_one, Nat.one_add, algPow_succ_eq_top_mul hb]
  | succ a ha ih =>
    rw [algPow_succ_eq_top_mul ha, submoduleMul_assoc, ih, add_right_comm,
      ← algPow_succ_eq_top_mul (by omega)]
theorem algPow_succ_eq_mul_top {i : ℕ} (hi : 1 ≤ i) :
    algPow R A (i + 1) = submoduleMul R A (algPow R A i) ⊤ := by
  rw [← algPow_one R A, algPow_add hi le_rfl]
/-- The power series $\mathcal{A}^i$ is antitone for $i \ge 1$. -/
theorem algPow_antitone {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) : algPow R A j ≤ algPow R A i := by
  have hstep : ∀ k : ℕ, 1 ≤ k → algPow R A (k + 1) ≤ algPow R A k := fun k hk ↦ by
    induction k, hk using Nat.le_induction with
    | base => rw [algPow_one]; exact le_top
    | succ k hk ih =>
      calc algPow R A (k + 1 + 1)
          = submoduleMul R A ⊤ (algPow R A (k + 1)) :=
            algPow_succ_eq_top_mul (Nat.le_add_right_of_le hk)
        _ ≤ submoduleMul R A ⊤ (algPow R A k) := submoduleMul_mono le_rfl ih
        _ = algPow R A (k + 1) := (algPow_succ_eq_top_mul hk).symm
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih => exact (hstep j (le_trans hi hj)).trans ih
end PowerFiltration
section Helpers
private def elemPow {A : Type*} [Mul A] (x : A) : ℕ → A
  | 0 => x
  | k + 1 => x * elemPow x k
@[simp] private lemma elemPow_zero {A : Type*} [Mul A] (x : A) : elemPow x 0 = x := rfl
private lemma elemPow_succ {A : Type*} [Mul A] (x : A) (k : ℕ) :
    elemPow x (k + 1) = x * elemPow x k := rfl
private lemma elemPow_add {A : Type*} [NonUnitalSemiring A] (x : A) (a b : ℕ) :
    elemPow x a * elemPow x b = elemPow x (a + b + 1) := by
  induction a with
  | zero => simp [elemPow]
  | succ a ih =>
    rw [show a + 1 + b + 1 = (a + b + 1) + 1 by omega, elemPow_succ x (a + b + 1), ← ih,
      ← mul_assoc, ← elemPow_succ]
private lemma elemPow_mul_self {A : Type*} [NonUnitalSemiring A] (x : A) (k : ℕ) :
    elemPow x k * x = elemPow x (k + 1) := by simpa using elemPow_add x k 0
private lemma top_mem_algPow_one {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
    (x : A) : x ∈ algPow R A 1 := by rw [algPow_one]; exact Submodule.mem_top
private lemma mul_mem_algPow {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] {a b c : ℕ} {x y : A}
    (hx : x ∈ algPow R A a) (hy : y ∈ algPow R A b) (ha : 1 ≤ a := by omega)
    (hb : 1 ≤ b := by omega) (hc1 : 1 ≤ c := by omega) (hc : c ≤ a + b := by omega) :
    x * y ∈ algPow R A c :=
  algPow_antitone hc1 hc (by rw [← algPow_add ha hb]; exact mul_mem_submoduleMul hx hy)
private lemma elemPow_mem_algPow {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] (x : A) (k : ℕ) :
    elemPow x k ∈ algPow R A (k + 1) := by
  induction k with
  | zero => exact top_mem_algPow_one x
  | succ k ih => exact mul_mem_algPow (top_mem_algPow_one x) ih
private lemma algPow_le_span_range_sup {F A : Type*} [Field F] [NonUnitalRing A] [Module F A]
    (g : ℕ → A) (d : ℕ)
    (hstep : ∀ k, algPow F A (k + d) ≤ Submodule.span F {g k} ⊔ algPow F A (k + 1 + d)) (m : ℕ) :
    algPow F A d ≤ Submodule.span F (Set.range fun i : Fin m ↦ g i.1) ⊔ algPow F A (m + d) := by
  induction m with
  | zero => rw [Nat.zero_add]; exact le_sup_right
  | succ m ihm =>
    refine ihm.trans (sup_le (le_trans (Submodule.span_mono ?_) le_sup_left)
      ((hstep m).trans (sup_le (le_trans (Submodule.span_mono ?_) le_sup_left) le_sup_right)))
    · rintro _ ⟨i, rfl⟩; exact ⟨i.castSucc, rfl⟩
    · rintro _ rfl; exact ⟨Fin.last m, rfl⟩
private lemma finrank_span_singleton_sup {F A : Type*} [Field F] [AddCommGroup A]
    [Module F A] [FiniteDimensional F A] {V : Submodule F A} {u : A} (huV : u ∉ V) :
    Module.finrank F (Submodule.span F {u} ⊔ V : Submodule F A) = Module.finrank F V + 1 :=
  (LinearEquiv.ofEq _ _ (sup_comm _ _)).finrank_eq.trans (Submodule.finrank_sup_span_singleton huV)
private lemma span_singleton_sup_eq_of_finrank_succ {F A : Type*} [Field F] [AddCommGroup A]
    [Module F A] [FiniteDimensional F A] {U V : Submodule F A} (hVU : V ≤ U)
    (hdim : Module.finrank F V + 1 = Module.finrank F U) {u : A} (huU : u ∈ U) (huV : u ∉ V) :
    Submodule.span F {u} ⊔ V = U :=
  Submodule.eq_of_le_of_finrank_eq (sup_le ((Submodule.span_singleton_le_iff_mem u U).mpr huU) hVU)
    ((finrank_span_singleton_sup huV).trans hdim)
private lemma exists_mem_not_mem_of_finrank_lt {F A : Type*} [Field F] [AddCommGroup A]
    [Module F A] [FiniteDimensional F A] {U V : Submodule F A}
    (h : Module.finrank F V < Module.finrank F U) : ∃ u ∈ U, u ∉ V := by
  by_contra! hall; have := Submodule.finrank_mono (s := U) (t := V) hall; omega
private lemma mem_span_singleton_sup_iff {F A : Type*} [Field F] [AddCommGroup A] [Module F A]
    {V : Submodule F A} {u z : A} :
    z ∈ Submodule.span F {u} ⊔ V ↔ ∃ c : F, ∃ v ∈ V, c • u + v = z := by
  rw [Submodule.mem_sup]
  refine ⟨fun ⟨y, hy, v, hv, h⟩ ↦ ?_, fun ⟨c, v, hv, h⟩ ↦
    ⟨c • u, Submodule.mem_span_singleton.mpr ⟨c, rfl⟩, v, hv, h⟩⟩
  rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩; exact ⟨c, v, hv, h⟩
private lemma map_mul_of_basis {F A B : Type*} [CommRing F] [NonUnitalRing A] [NonUnitalRing B]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    [Module F B] [IsScalarTower F B B] [SMulCommClass F B B]
    {n : ℕ} (b : Module.Basis (Fin n) F A) (e : A ≃ₗ[F] B)
    (h : ∀ i j : Fin n, e (b i * b j) = e (b i) * e (b j)) (x y : A) : e (x * y) = e x * e y := by
  conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
  conv_rhs => rw [← b.sum_repr x, ← b.sum_repr y]
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum, smul_mul_assoc, mul_smul_comm, map_smul, h]
private lemma finrank_coords_interval {F M : Type*} [Field F] [AddCommGroup M] [Module F M]
    {n : ℕ} (e : M ≃ₗ[F] (Fin n → F)) {a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n) (S : Submodule F M)
    (hS : ∀ x : M, x ∈ S ↔ ∀ k : Fin n, (k.1 < a ∨ b ≤ k.1) → e x k = 0) :
    Module.finrank F S = b - a := by
  let eqv : S ≃ₗ[F] (Fin (b - a) → F) :=
    { toFun := fun x j ↦ e x.1 ⟨j.1 + a, by omega⟩
      invFun := fun v ↦ ⟨e.symm fun k ↦ if hk : a ≤ k.1 ∧ k.1 < b then v ⟨k.1 - a, by omega⟩ else 0,
        (hS _).mpr fun k hk ↦ by
          simp only [LinearEquiv.apply_symm_apply, dite_eq_right_iff]; intro hp; omega⟩
      left_inv := fun x ↦ Subtype.ext <| e.injective <| funext fun k ↦ by
        simp only [LinearEquiv.apply_symm_apply]; split_ifs with hk
        · exact congrArg (e x.1) (Fin.ext (by dsimp; omega))
        · exact ((hS x.1).mp x.2 k (by omega)).symm
      right_inv := fun v ↦ funext fun j ↦ by
        simp only [LinearEquiv.apply_symm_apply]; split_ifs with hj
        · exact congrArg v (Fin.ext (by dsimp; omega))
        · omega
      map_add' := fun x y ↦ by ext j; simp
      map_smul' := fun c x ↦ by ext j; simp }
  simpa using eqv.finrank_eq.trans (Module.finrank_pi F)
end Helpers
section NullFiliform
private def mu0Tail (F : Type*) [Field F] (n m : ℕ) : Submodule F (Mu0 F n) where
  carrier := {x : Mu0 F n | ∀ k : Fin n, k.1 < m → x.coords k = 0}
  add_mem' hx hy k hk := by simp [hx k hk, hy k hk]
  zero_mem' _ _ := rfl
  smul_mem' c x hx k hk := by simp [hx k hk]
private lemma algPow_mu0_eq (F : Type*) [Field F] (n : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    algPow F (Mu0 F n) i = mu0Tail F n (i - 1) := by
  induction i, hi using Nat.le_induction with
  | base => ext x; simp [mu0Tail]
  | succ i hi ih =>
    rw [algPow_succ_eq_top_mul hi, ih, Nat.add_sub_cancel]
    refine le_antisymm (submoduleMul_le fun x _ y hy k hk ↦ ?_) fun z hz ↦ ?_
    · rw [Mu0.mul_coords]; refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [Finset.mem_filter] at hp; rw [hy p.2 (by omega), mul_zero]
    · rw [Mu0.eq_sum_coords_smul_e z]; refine Submodule.sum_mem _ fun k _ ↦ ?_
      by_cases hk : k.1 < i
      · rw [hz k hk, zero_smul]; exact Submodule.zero_mem _
      · refine Submodule.smul_mem _ (z.coords k) ?_
        have hmul : Mu0.e F n ⟨0, by omega⟩ * Mu0.e F n ⟨k.1 - 1, by omega⟩ = Mu0.e F n k := by
          simpa [Fin.ext_iff, Nat.sub_add_cancel (by omega : 1 ≤ k.1)] using
            Mu0.e_mul_e_of_lt (R := F) (i := ⟨0, by omega⟩) (j := ⟨k.1 - 1, by omega⟩)
              (by dsimp; omega)
        rw [← hmul]; refine mul_mem_submoduleMul Submodule.mem_top fun j hj ↦ ?_
        have hne : j ≠ ⟨k.1 - 1, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        simp [Mu0.e_coords, hne]
/-- The canonical model algebra $\mu_0$ is an $n$-dimensional null-filiform associative algebra. -/
theorem isNullFiliform_mu0 (F : Type*) [Field F] (n : ℕ) : IsNullFiliform F (Mu0 F n) n := by
  rw [isNullFiliform_iff]
  refine ⟨by simpa using (Mu0.coordsLinearEquiv F n).finrank_eq.trans (Module.finrank_pi F),
    fun i hi1 hin ↦ ?_⟩
  rw [algPow_mu0_eq F n hi1]
  have hfr := finrank_coords_interval (Mu0.coordsLinearEquiv F n) (a := i - 1) (b := n)
    (by omega) le_rfl (mu0Tail F n (i - 1)) fun x ↦ by
      simp only [Mu0.coordsLinearEquiv_apply]
      exact ⟨fun hx k hk ↦ hx k (hk.resolve_right (by omega)), fun hx k hk ↦ hx k (Or.inl hk)⟩
  omega
/-- The canonical model algebra $\mu_0$ is nilpotent. -/
theorem isNilpotentAlgebra_mu0 (F : Type*) [Field F] (n : ℕ) : IsNilpotentAlgebra F (Mu0 F n) := by
  rw [isNilpotentAlgebra_iff]; refine ⟨n + 1, by omega, ?_⟩
  rw [algPow_mu0_eq F n (by omega), Nat.add_sub_cancel, Submodule.eq_bot_iff]
  intro x hx; ext k; exact hx k k.2
/-- **Theorem 1.1** (`\label{2.1}`, `main.tex`, lines 132–138): Every $n$-dimensional
null-filiform associative algebra over a field $F$ is isomorphic to $\mu_0$. -/
theorem nullFiliform_nonUnitalAlgEquiv_mu0 {F A : Type*} [Field F] [NonUnitalRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] [FiniteDimensional F A]
    {n : ℕ} (hA : IsNullFiliform F A n) : Nonempty (A ≃ₙₐ[F] Mu0 F n) := by
  rw [isNullFiliform_iff] at hA; rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Subsingleton A := Module.finrank_zero_iff.mp hA.1
    have : Subsingleton (Mu0 F 0) := ⟨fun x y ↦ Mu0.ext (funext fun i ↦ Fin.elim0 i)⟩
    exact ⟨{
      toFun := fun _ ↦ 0, invFun := fun _ ↦ 0
      left_inv := fun _ ↦ Subsingleton.elim _ _, right_inv := fun _ ↦ Subsingleton.elim _ _
      map_mul' := fun _ _ ↦ Subsingleton.elim _ _, map_add' := fun _ _ ↦ Subsingleton.elim _ _
      map_smul' := fun _ _ ↦ Subsingleton.elim _ _ }⟩
  · have hfr1 := hA.2 1 le_rfl (by omega); have hfr2 := hA.2 2 (by omega) (by omega)
    obtain ⟨x, hx1, hx2⟩ :=
      exists_mem_not_mem_of_finrank_lt (U := algPow F A 1) (V := algPow F A 2) (by omega)
    have hsup1 : Submodule.span F {x} ⊔ algPow F A 2 = algPow F A 1 :=
      span_singleton_sup_eq_of_finrank_succ
        (algPow_antitone (R := F) (A := A) le_rfl (by omega)) (by omega) hx1 hx2
    have hstep : ∀ k : ℕ,
        algPow F A (k + 1) ≤ Submodule.span F {elemPow x k} ⊔ algPow F A (k + 1 + 1) := fun k ↦ by
      induction k with
      | zero => exact hsup1.symm.le
      | succ k ih =>
        rw [algPow_succ_eq_top_mul (Nat.le_add_left 1 k), ← algPow_one F A]
        refine submoduleMul_le fun a ha b hb ↦ ?_
        rw [← hsup1] at ha; rcases mem_span_singleton_sup_iff.mp ha with ⟨c₁, a₂, ha₂, rfl⟩
        rcases mem_span_singleton_sup_iff.mp (ih hb) with ⟨c₂, b₂, hb₂, rfl⟩
        have heq : (c₁ • x + a₂) * (c₂ • elemPow x k + b₂) = (c₁ * c₂) • elemPow x (k + 1) +
            (c₁ • (x * b₂) + a₂ * (c₂ • elemPow x k + b₂)) := by
          rw [add_mul, smul_mul_assoc, mul_add x, mul_smul_comm, smul_add, smul_smul,
            elemPow_succ, add_assoc]
        rw [heq]; exact Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨c₁ * c₂, rfl⟩)
          (Submodule.add_mem _ (Submodule.smul_mem _ c₁ (mul_mem_algPow hx1 hb₂))
            (mul_mem_algPow ha₂ hb))
    have hbot : algPow F A (n + 1) = ⊥ :=
      Submodule.finrank_eq_zero.mp (by simpa using hA.2 (n + 1) (by omega) le_rfl)
    have hpow_zero : ∀ k : ℕ, n ≤ k → elemPow x k = 0 := fun k hk ↦ by
      have hmem : elemPow x k ∈ algPow F A (n + 1) :=
        algPow_antitone (by omega) (Nat.add_le_add_right hk 1) (elemPow_mem_algPow x k)
      rwa [hbot, Submodule.mem_bot] at hmem
    have htop_span :
        (⊤ : Submodule F A) ≤ Submodule.span F (Set.range fun i : Fin n ↦ elemPow x i.1) := by
      simpa [algPow_one, hbot] using algPow_le_span_range_sup (elemPow x) 1 hstep n
    let b : Module.Basis (Fin n) F A :=
      basisOfTopLeSpanOfCardEqFinrank (fun i : Fin n ↦ elemPow x i.1) htop_span (by simp [hA.1])
    have hb_apply : ∀ i : Fin n, b i = elemPow x i.1 :=
      congrFun (coe_basisOfTopLeSpanOfCardEqFinrank _ htop_span _)
    let eLin : A ≃ₗ[F] Mu0 F n := b.equiv (Mu0.basis F n) (Equiv.refl (Fin n))
    have heLin_b : ∀ i : Fin n, eLin (b i) = Mu0.e F n i := fun i ↦ by simp [eLin]
    refine ⟨nonUnitalAlgEquivOfLinearEquiv eLin (map_mul_of_basis b eLin fun i j ↦ ?_)⟩
    rw [heLin_b, heLin_b, hb_apply, hb_apply, elemPow_add]
    by_cases hij : i.1 + j.1 + 1 < n
    · rw [Mu0.e_mul_e_of_lt hij, ← hb_apply ⟨i.1 + j.1 + 1, hij⟩, heLin_b]
    · rw [Mu0.e_mul_e_of_ge (by omega), hpow_zero _ (by omega), map_zero]
end NullFiliform
section FiliformModels
private def filiformTail (F : Type*) [Field F] (n : ℕ) (α γ : F) (i : ℕ) :
    Submodule F (FiliformModel F n α γ) where
  carrier := {x : FiliformModel F n α γ |
    (∀ k : Fin n, k.1 < i - 1 → x.coords k = 0) ∧ (∀ k : Fin n, k.1 + 1 = n → x.coords k = 0)}
  add_mem' hx hy := ⟨fun k hk ↦ by simp [hx.1 k hk, hy.1 k hk],
    fun k hk ↦ by simp [hx.2 k hk, hy.2 k hk]⟩
  zero_mem' := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  smul_mem' c x hx := ⟨fun k hk ↦ by simp [hx.1 k hk], fun k hk ↦ by simp [hx.2 k hk]⟩
private lemma mul_coords_filiformModel_eq_zero {F : Type*} [Field F] {n : ℕ} {α γ : F}
    {x y : FiliformModel F n α γ} {k : Fin n}
    (hsum : k.1 + 1 < n →
      ∀ p : Fin n × Fin n, p.1.1 + p.2.1 + 1 = k.1 → x.coords p.1 * y.coords p.2 = 0)
    (hex : ∀ _ : 3 ≤ n, k.1 + 2 = n →
      α * x.coords ⟨0, by omega⟩ * y.coords ⟨n - 1, by omega⟩ +
        γ * x.coords ⟨n - 1, by omega⟩ * y.coords ⟨n - 1, by omega⟩ = 0) :
    (x * y).coords k = 0 := by
  rw [FiliformModel.mul_coords]
  have h1 : (if k.1 + 1 < n then
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1.1 + p.2.1 + 1 = k.1),
        x.coords p.1 * y.coords p.2 else 0) = 0 := by
    split_ifs with hk; · exact Finset.sum_eq_zero fun p hp ↦ hsum hk p (Finset.mem_filter.mp hp).2
    · rfl
  have h2 : (if h : 3 ≤ n ∧ k.1 + 2 = n then
      α * x.coords ⟨0, by omega⟩ * y.coords ⟨n - 1, by omega⟩ +
        γ * x.coords ⟨n - 1, by omega⟩ * y.coords ⟨n - 1, by omega⟩ else 0) = 0 := by
    split_ifs with h; · exact hex h.1 h.2
    · rfl
  rw [h1, h2, add_zero]
private lemma filiformTail_le_submoduleMul {F : Type*} [Field F] {n i : ℕ} (hi : 1 ≤ i)
    (α γ : F) {U : Submodule F (FiliformModel F n α γ)} (hU : filiformTail F n α γ i ≤ U) :
    filiformTail F n α γ (i + 1) ≤ submoduleMul F (FiliformModel F n α γ) ⊤ U := by
  intro z hz; rw [FiliformModel.eq_sum_coords_smul_e z]; refine Submodule.sum_mem _ fun k _ ↦ ?_
  by_cases hki : k.1 < (i + 1) - 1
  · rw [hz.1 k hki, zero_smul]; exact Submodule.zero_mem _
  · by_cases hkn : k.1 + 1 = n
    · rw [hz.2 k hkn, zero_smul]; exact Submodule.zero_mem _
    · refine Submodule.smul_mem _ (z.coords k) (submoduleMul_mono le_rfl hU ?_)
      have hmul : FiliformModel.e F n α γ ⟨0, by omega⟩ *
          FiliformModel.e F n α γ ⟨k.1 - 1, by omega⟩ = FiliformModel.e F n α γ k := by
        simpa [Fin.ext_iff, Nat.sub_add_cancel (by omega : 1 ≤ k.1)] using
          FiliformModel.e_mul_e_of_lt (R := F) (α := α) (γ := γ)
            (i := ⟨0, by omega⟩) (j := ⟨k.1 - 1, by omega⟩) (by dsimp; omega)
      rw [← hmul]; refine mul_mem_submoduleMul Submodule.mem_top ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩ <;>
        (have hne : j ≠ ⟨k.1 - 1, by omega⟩ := fun h ↦ by
           have := congrArg Fin.val h; dsimp at this; omega
         simp [FiliformModel.e_coords, hne])
private lemma algPow_filiformModel_eq (F : Type*) [Field F] {n : ℕ} (hn : 3 < n) (α γ : F)
    {i : ℕ} (hi : 2 ≤ i) : algPow F (FiliformModel F n α γ) i = filiformTail F n α γ i := by
  induction i, hi using Nat.le_induction with
  | base =>
    rw [show (2 : ℕ) = 1 + 1 from rfl, algPow_succ_eq_top_mul le_rfl, algPow_one]
    refine le_antisymm (submoduleMul_le fun x _ y _ ↦ ⟨fun k hk ↦
      mul_coords_filiformModel_eq_zero (fun _ _ _ ↦ by omega) (fun _ _ ↦ by omega),
      fun k hk ↦ FiliformModel.mul_coords_last x y hk⟩)
      (filiformTail_le_submoduleMul le_rfl α γ le_top)
  | succ i hi ih =>
    rw [algPow_succ_eq_top_mul (by omega), ih]
    refine le_antisymm (submoduleMul_le fun x _ y hy ↦ ⟨fun k hk ↦
      mul_coords_filiformModel_eq_zero (fun _ p _ ↦ by rw [hy.1 p.2 (by omega), mul_zero])
        (fun _ _ ↦ by simp [hy.2 ⟨n - 1, by omega⟩ (by dsimp; omega)]),
      fun k hk ↦ FiliformModel.mul_coords_last x y hk⟩)
      (filiformTail_le_submoduleMul (by omega) α γ le_rfl)
/-- For $n > 3$, every parameterized algebra `FiliformModel F n α γ` is an $n$-dimensional
filiform associative algebra. -/
theorem isFiliform_filiformModel (F : Type*) [Field F] {n : ℕ} (hn : 3 < n) (α γ : F) :
    IsFiliform F (FiliformModel F n α γ) n := by
  rw [isFiliform_iff]; refine ⟨by simpa using
    (FiliformModel.coordsLinearEquiv F n α γ).finrank_eq.trans (Module.finrank_pi F),
    fun i hi2 hin ↦ ?_⟩
  rw [algPow_filiformModel_eq F hn α γ hi2]
  have hfr := finrank_coords_interval (FiliformModel.coordsLinearEquiv F n α γ)
    (a := i - 1) (b := n - 1) (by omega) (by omega) (filiformTail F n α γ i) fun x ↦ by
      simp only [FiliformModel.coordsLinearEquiv_apply]
      exact ⟨fun hx k hk ↦ hk.elim (hx.1 k) fun h ↦ hx.2 k (by omega),
       fun hx ↦ ⟨fun k hk ↦ hx k (Or.inl hk), fun k hk ↦ hx k (Or.inr (by omega))⟩⟩
  omega
theorem isFiliform_mu11 (F : Type*) [Field F] {n : ℕ} (hn : 3 < n) :
    IsFiliform F (Mu11 F n) n := isFiliform_filiformModel F hn 0 0
theorem isFiliform_mu12 (F : Type*) [Field F] {n : ℕ} (hn : 3 < n) :
    IsFiliform F (Mu12 F n) n := isFiliform_filiformModel F hn 0 1
theorem isFiliform_mu13 (F : Type*) [Field F] {n : ℕ} (hn : 3 < n) :
    IsFiliform F (Mu13 F n) n := isFiliform_filiformModel F hn 1 0
theorem isFiliform_mu14 (F : Type*) [Field F] {n : ℕ} (hn : 3 < n) :
    IsFiliform F (Mu14 F n) n := isFiliform_filiformModel F hn 1 1
/-- The left annihilator $\{z \in A \mid \forall y \in A, z y = 0\}$ of a non-unital `R`-algebra. -/
def leftAnnihilator (R A : Type*) [CommRing R] [NonUnitalRing A] [Module R A]
    [IsScalarTower R A A] : Submodule R A where
  carrier := {z : A | ∀ y : A, z * y = 0}
  add_mem' hz₁ hz₂ y := by rw [add_mul, hz₁ y, hz₂ y, add_zero]
  zero_mem' y := zero_mul y
  smul_mem' c z hz y := by rw [smul_mul_assoc, hz y, smul_zero]
@[simp] theorem mem_leftAnnihilator_iff {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
    [IsScalarTower R A A] {z : A} : z ∈ leftAnnihilator R A ↔ ∀ y : A, z * y = 0 := Iff.rfl
/-- A non-unital algebra equivalence induces a linear equivalence between left annihilators. -/
def leftAnnihilatorLinearEquiv {R A B : Type*} [CommRing R] [NonUnitalRing A] [NonUnitalRing B]
    [Module R A] [IsScalarTower R A A] [Module R B] [IsScalarTower R B B]
    (e : A ≃ₙₐ[R] B) : leftAnnihilator R A ≃ₗ[R] leftAnnihilator R B where
  toFun z := ⟨e z.1, fun y ↦ by rw [← e.apply_symm_apply y, ← map_mul, z.2 (e.symm y), map_zero]⟩
  invFun w := ⟨e.symm w.1, fun x ↦ by rw [← e.symm_apply_apply x, ← map_mul, w.2 (e x), map_zero]⟩
  left_inv z := Subtype.ext (e.symm_apply_apply z.1)
  right_inv w := Subtype.ext (e.apply_symm_apply w.1)
  map_add' z₁ z₂ := Subtype.ext (map_add e z₁.1 z₂.1)
  map_smul' c z := Subtype.ext (map_smul e c z.1)
private lemma mul_comm_filiformModel_zero (F : Type*) [Field F] (n : ℕ) (γ : F)
    (x y : FiliformModel F n 0 γ) : x * y = y * x := by
  ext k; rw [FiliformModel.mul_coords, FiliformModel.mul_coords]
  have hsum := congrArg (fun u : Mu0 F n ↦ u.coords k) (mul_comm (⟨x.coords⟩ : Mu0 F n) ⟨y.coords⟩)
  simp only [Mu0.mul_coords] at hsum; rw [hsum]; split_ifs <;> ring
private lemma not_mul_comm_filiformModel_of_ne_zero {F : Type*} [Field F] {n : ℕ} (hn : 3 < n)
    {α : F} (hα : α ≠ 0) (γ : F) : ¬ ∀ x y : FiliformModel F n α γ, x * y = y * x := fun hcomm ↦ by
  have h1 := FiliformModel.e_zero_mul_e_last (R := F) (n := n) (α := α) (γ := γ) (by omega)
  have h2 := FiliformModel.e_last_mul_e_of_lt (R := F) (n := n) (α := α) (γ := γ)
    (j := ⟨0, by omega⟩) (by dsimp; omega)
  have heq := hcomm (FiliformModel.e F n α γ ⟨0, by omega⟩)
    (FiliformModel.e F n α γ ⟨n - 1, by omega⟩)
  rw [h1, h2] at heq
  have hcoord := congrArg (fun u : FiliformModel F n α γ ↦ u.coords ⟨n - 2, by omega⟩) heq
  simp [FiliformModel.e_coords, hα] at hcoord
private lemma mem_leftAnnihilator_filiformModel_iff {F : Type*} [Field F] {n : ℕ} (hn : 3 < n)
    {α γ : F} {z : FiliformModel F n α γ} :
    z ∈ leftAnnihilator F (FiliformModel F n α γ) ↔
      (∀ i : Fin n, i.1 + 2 < n → z.coords i = 0) ∧ γ * z.coords ⟨n - 1, by omega⟩ = 0 := by
  rw [mem_leftAnnihilator_iff]; refine ⟨fun hz ↦ ?_, ?_⟩
  · have hfirst : ∀ i : Fin n, i.1 + 2 < n → z.coords i = 0 := fun i hi ↦ by
      have h0 := congrArg (fun u : FiliformModel F n α γ ↦ u.coords ⟨i.1 + 1, by omega⟩)
        (hz (FiliformModel.e F n α γ ⟨0, by omega⟩))
      rw [FiliformModel.mul_coords, FiliformModel.zero_coords, Pi.zero_apply] at h0
      have hne : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      have hlt : (⟨i.1 + 1, by omega⟩ : Fin n).1 + 1 < n := by dsimp; omega
      simp only [FiliformModel.e_coords, hne, ↓reduceIte, mul_zero, add_zero, dite_eq_ite,
        ite_self, hlt] at h0
      rw [Finset.sum_eq_single (i, ⟨0, by omega⟩)] at h0
      · simpa using h0
      · intro p hp hne; rw [Finset.mem_filter] at hp
        have hp2 : p.2 ≠ ⟨0, by omega⟩ := fun h2 ↦ hne <| Prod.ext
          (Fin.ext (by have := congrArg Fin.val h2; dsimp at hp this ⊢; omega)) h2
        simp [hp2]
      · intro hmem; exfalso; apply hmem; simp
    refine ⟨hfirst, ?_⟩
    have hlast := congrArg (fun u : FiliformModel F n α γ ↦ u.coords ⟨n - 2, by omega⟩)
      (hz (FiliformModel.e F n α γ ⟨n - 1, by omega⟩))
    rw [FiliformModel.mul_coords, FiliformModel.zero_coords, Pi.zero_apply] at hlast
    have hmain : (if (⟨n - 2, by omega⟩ : Fin n).1 + 1 < n then
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1.1 + p.2.1 + 1 = n - 2),
          z.coords p.1 * (FiliformModel.e F n α γ ⟨n - 1, by omega⟩).coords p.2 else 0) = 0 := by
      split_ifs with hlt
      · refine Finset.sum_eq_zero fun p hp ↦ ?_
        rw [Finset.mem_filter] at hp; rw [hfirst p.1 (by omega), zero_mul]
      · rfl
    dsimp at hmain hlast; rw [hmain, zero_add] at hlast; split_ifs at hlast with hcond
    · simpa [hfirst ⟨0, by omega⟩ (by dsimp; omega), FiliformModel.e_coords] using hlast
    · exfalso; exact hcond ⟨by omega, by omega⟩
  · rintro ⟨hfirst, hγ⟩ y; ext k
    exact mul_coords_filiformModel_eq_zero (fun _ p _ ↦ by rw [hfirst p.1 (by omega), zero_mul])
      fun _ _ ↦ by rw [hfirst ⟨0, by omega⟩ (by dsimp; omega), mul_zero, zero_mul, zero_add, hγ,
        zero_mul]
private lemma finrank_leftAnnihilator_zero {F : Type*} [Field F] {n : ℕ} (hn : 3 < n) (α : F) :
    Module.finrank F (leftAnnihilator F (FiliformModel F n α 0)) = 2 := by
  have hfr := finrank_coords_interval (FiliformModel.coordsLinearEquiv F n α 0)
    (a := n - 2) (b := n) (by omega) le_rfl (leftAnnihilator F (FiliformModel F n α 0)) fun z ↦ by
      rw [mem_leftAnnihilator_filiformModel_iff hn]
      simp only [FiliformModel.coordsLinearEquiv_apply]
      exact ⟨fun hz k hk ↦ hz.1 k (by omega),
        fun hz ↦ ⟨fun k hk ↦ hz k (Or.inl (by omega)), zero_mul _⟩⟩
  omega
private lemma finrank_leftAnnihilator_ne_zero {F : Type*} [Field F] {n : ℕ} (hn : 3 < n) (α : F)
    {γ : F} (hγ : γ ≠ 0) : Module.finrank F (leftAnnihilator F (FiliformModel F n α γ)) = 1 := by
  have hfr := finrank_coords_interval (FiliformModel.coordsLinearEquiv F n α γ)
    (a := n - 2) (b := n - 1) (by omega) (by omega)
    (leftAnnihilator F (FiliformModel F n α γ)) fun z ↦ by
      rw [mem_leftAnnihilator_filiformModel_iff hn, mul_eq_zero, or_iff_right hγ]
      simp only [FiliformModel.coordsLinearEquiv_apply]
      refine ⟨fun hz k hk ↦ hk.elim (fun h ↦ hz.1 k (by omega)) fun h ↦ ?_,
        fun hz ↦ ⟨fun k hk ↦ hz k (Or.inl (by omega)), hz ⟨n - 1, by omega⟩ (Or.inr le_rfl)⟩⟩
      rw [show k = ⟨n - 1, by omega⟩ from Fin.ext (by dsimp; omega)]; exact hz.2
  omega
private lemma not_nonempty_equiv_of_comm_ne_zero {F : Type*} [Field F] {n : ℕ} (hn : 3 < n)
    (γ₁ : F) {α₂ : F} (hα₂ : α₂ ≠ 0) (γ₂ : F) :
    ¬ Nonempty (FiliformModel F n 0 γ₁ ≃ₙₐ[F] FiliformModel F n α₂ γ₂) := by
  rintro ⟨e⟩; refine not_mul_comm_filiformModel_of_ne_zero hn hα₂ γ₂ fun x y ↦ ?_
  calc x * y = e (e.symm x * e.symm y) := by simp
    _ = e (e.symm y * e.symm x) := by rw [mul_comm_filiformModel_zero F n γ₁]
    _ = y * x := by simp
theorem not_nonempty_mu11_equiv_mu12 {F : Type*} [Field F] {n : ℕ} (hn : 3 < n) :
    ¬ Nonempty (Mu11 F n ≃ₙₐ[F] Mu12 F n) := by
  rintro ⟨e⟩; have hfr := (leftAnnihilatorLinearEquiv e).finrank_eq
  rw [finrank_leftAnnihilator_zero hn 0,
    finrank_leftAnnihilator_ne_zero hn 0 (one_ne_zero : (1 : F) ≠ 0)] at hfr; omega
theorem not_nonempty_mu11_equiv_mu13 {F : Type*} [Field F] {n : ℕ} (hn : 3 < n) :
    ¬ Nonempty (Mu11 F n ≃ₙₐ[F] Mu13 F n) := not_nonempty_equiv_of_comm_ne_zero hn 0 one_ne_zero 0
theorem not_nonempty_mu11_equiv_mu14 {F : Type*} [Field F] {n : ℕ} (hn : 3 < n) :
    ¬ Nonempty (Mu11 F n ≃ₙₐ[F] Mu14 F n) := not_nonempty_equiv_of_comm_ne_zero hn 0 one_ne_zero 1
theorem not_nonempty_mu12_equiv_mu13 {F : Type*} [Field F] {n : ℕ} (hn : 3 < n) :
    ¬ Nonempty (Mu12 F n ≃ₙₐ[F] Mu13 F n) := not_nonempty_equiv_of_comm_ne_zero hn 1 one_ne_zero 0
theorem not_nonempty_mu12_equiv_mu14 {F : Type*} [Field F] {n : ℕ} (hn : 3 < n) :
    ¬ Nonempty (Mu12 F n ≃ₙₐ[F] Mu14 F n) := not_nonempty_equiv_of_comm_ne_zero hn 1 one_ne_zero 1
theorem not_nonempty_mu13_equiv_mu14 {F : Type*} [Field F] {n : ℕ} (hn : 3 < n) :
    ¬ Nonempty (Mu13 F n ≃ₙₐ[F] Mu14 F n) := by
  rintro ⟨e⟩; have hfr := (leftAnnihilatorLinearEquiv e).finrank_eq
  rw [finrank_leftAnnihilator_zero hn 1,
    finrank_leftAnnihilator_ne_zero hn 1 (one_ne_zero : (1 : F) ≠ 0)] at hfr; omega
end FiliformModels
section FiliformClassification
private lemma exists_sq_not_mem_algPow_three {F A : Type*} [Field F] [NonUnitalRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] [FiniteDimensional F A]
    {n : ℕ} (hn : 3 < n) (hA : IsFiliform F A n) : ∃ u : A, u * u ∉ algPow F A 3 := by
  rw [isFiliform_iff] at hA; by_contra! hsq
  have hsym : ∀ x y : A, x * y + y * x ∈ algPow F A 3 := fun x y ↦ by
    rw [show x * y + y * x = (x + y) * (x + y) - x * x - y * y by
      simp only [add_mul, mul_add]; abel]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ (hsq (x + y)) (hsq x)) (hsq y)
  have hfr1 : Module.finrank F (algPow F A 1) = n := by rw [algPow_one, finrank_top, hA.1]
  have hfr2 := hA.2 2 le_rfl (by omega); have hfr3 := hA.2 3 (by omega) (by omega)
  have hfr4 := hA.2 4 (by omega) (by omega)
  obtain ⟨u, hu1, hu2⟩ := exists_mem_not_mem_of_finrank_lt (U := algPow F A 1)
    (V := algPow F A 2) (by omega)
  let W : Submodule F A := Submodule.span F {u} ⊔ algPow F A 2
  have hW_le : W ≤ algPow F A 1 := by rw [algPow_one]; exact le_top
  have hfrW : Module.finrank F W = n - 1 := by rw [finrank_span_singleton_sup hu2, hfr2]; omega
  obtain ⟨v, hv1, hvW⟩ := exists_mem_not_mem_of_finrank_lt (U := algPow F A 1) (V := W) (by omega)
  have hsup1 : Submodule.span F {v} ⊔ W = algPow F A 1 :=
    span_singleton_sup_eq_of_finrank_succ hW_le (by omega) hv1 hvW
  have hdecomp : ∀ x : A, ∃ c₁ c₂ : F, ∃ w ∈ algPow F A 2, (c₁ • v + c₂ • u) + w = x := fun x ↦ by
    have hx : x ∈ Submodule.span F {v} ⊔ W := by rw [hsup1]; exact top_mem_algPow_one x
    rcases mem_span_singleton_sup_iff.mp hx with ⟨c₁, y, hy, rfl⟩
    rcases mem_span_singleton_sup_iff.mp hy with ⟨c₂, w, hw, rfl⟩; exact ⟨c₁, c₂, w, hw, by abel⟩
  have h2_le : algPow F A 2 ≤ Submodule.span F {v * u} ⊔ algPow F A 3 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, algPow_succ_eq_top_mul le_rfl, algPow_one]
    refine submoduleMul_le fun x _ y _ ↦ ?_
    rcases hdecomp x with ⟨c₁, c₂, w₁, hw₁, rfl⟩; rcases hdecomp y with ⟨d₁, d₂, w₂, hw₂, rfl⟩
    have heq : ((c₁ • v + c₂ • u) + w₁) * ((d₁ • v + d₂ • u) + w₂) = (c₁ * d₂ - c₂ * d₁) • (v * u) +
        (((c₁ * d₁) • (v * v) + (c₂ * d₁) • (v * u + u * v) + (c₂ * d₂) • (u * u)) +
          ((c₁ • v + c₂ • u) * w₂ + w₁ * ((d₁ • v + d₂ • u) + w₂))) := by
      rw [add_mul, mul_add (c₁ • v + c₂ • u), add_mul (c₁ • v), mul_add, mul_add]
      simp only [smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, sub_smul,
        mul_comm d₁, mul_comm d₂]; abel
    rw [heq]; exact Submodule.add_mem_sup
      (Submodule.mem_span_singleton.mpr ⟨c₁ * d₂ - c₂ * d₁, rfl⟩)
      (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (hsq v)) (Submodule.smul_mem _ _ (hsym v u)))
        (Submodule.smul_mem _ _ (hsq u)))
        (Submodule.add_mem _ (mul_mem_algPow (top_mem_algPow_one _) hw₂)
          (mul_mem_algPow hw₁ (top_mem_algPow_one _))))
  have h3_le : algPow F A 3 ≤ algPow F A 4 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, algPow_succ_eq_top_mul (by omega)]
    refine submoduleMul_le fun x _ z hz ↦ ?_
    rcases hdecomp x with ⟨c₁, c₂, w₁, hw₁, rfl⟩
    rcases mem_span_singleton_sup_iff.mp (h2_le hz) with ⟨d, w₃, hw₃, rfl⟩
    have hvvu : v * (v * u) ∈ algPow F A 4 := by rw [← mul_assoc]; exact mul_mem_algPow (hsq v) hu1
    have huvu : u * (v * u) ∈ algPow F A 4 := by
      rw [show u * (v * u) = (v * u + u * v) * u - v * (u * u) by
        simp only [add_mul, mul_assoc, add_sub_cancel_left]]
      exact Submodule.sub_mem _ (mul_mem_algPow (hsym v u) hu1) (mul_mem_algPow hv1 (hsq u))
    have heq : ((c₁ • v + c₂ • u) + w₁) * (d • (v * u) + w₃) =
        (c₁ * d) • (v * (v * u)) + (c₂ * d) • (u * (v * u)) +
          (c₁ • v + c₂ • u) * w₃ + w₁ * (d • (v * u) + w₃) := by
      rw [add_mul, mul_add (c₁ • v + c₂ • u), add_mul (c₁ • v)]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm d, add_assoc]
    rw [heq]; exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ hvvu) (Submodule.smul_mem _ _ huvu))
      (mul_mem_algPow (top_mem_algPow_one _) hw₃)) (mul_mem_algPow hw₁ hz)
  have := Submodule.finrank_mono h3_le; omega
private lemma exists_filiformModel_equiv {F A : Type*} [Field F] [NonUnitalRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] [FiniteDimensional F A]
    {n : ℕ} (hn : 3 < n) (hA : IsFiliform F A n) :
    ∃ α γ : F, Nonempty (A ≃ₙₐ[F] FiliformModel F n α γ) := by
  obtain ⟨u, hu3⟩ := exists_sq_not_mem_algPow_three hn hA; rw [isFiliform_iff] at hA
  have hu1 : u ∈ algPow F A 1 := top_mem_algPow_one u
  have hu2 : u ∉ algPow F A 2 := fun h ↦ hu3 (mul_mem_algPow h h)
  have huu2 : elemPow u 1 ∈ algPow F A 2 := elemPow_mem_algPow u 1
  have hfr1 : Module.finrank F (algPow F A 1) = n := by rw [algPow_one, finrank_top, hA.1]
  have hfr2 := hA.2 2 le_rfl (by omega); have hfr3 := hA.2 3 (by omega) (by omega)
  have hsup2 : Submodule.span F {elemPow u 1} ⊔ algPow F A 3 = algPow F A 2 :=
    span_singleton_sup_eq_of_finrank_succ (algPow_antitone (by omega) (by omega))
      (by omega) huu2 hu3
  let W : Submodule F A := Submodule.span F {u} ⊔ algPow F A 2
  have hW_le : W ≤ algPow F A 1 := by rw [algPow_one]; exact le_top
  have hfrW : Module.finrank F W = n - 1 := by rw [finrank_span_singleton_sup hu2, hfr2]; omega
  obtain ⟨v₀, hv₀1, hv₀W⟩ := exists_mem_not_mem_of_finrank_lt (U := algPow F A 1) (V := W)
    (by omega)
  have hv₀u : v₀ * u ∈ algPow F A 2 := mul_mem_algPow hv₀1 hu1
  rw [← hsup2] at hv₀u; rcases mem_span_singleton_sup_iff.mp hv₀u with ⟨μ, w₃, hw₃, hμ⟩
  let v : A := v₀ - μ • u
  have hv1 : v ∈ algPow F A 1 := top_mem_algPow_one v
  have hvW : v ∉ W := fun h ↦ hv₀W <| by
    have huW : μ • u ∈ W := Submodule.mem_sup_left (Submodule.mem_span_singleton.mpr ⟨μ, rfl⟩)
    simpa [v] using Submodule.add_mem W h huW
  have hsup1 : Submodule.span F {v} ⊔ W = algPow F A 1 :=
    span_singleton_sup_eq_of_finrank_succ hW_le (by omega) hv1 hvW
  have hvu : v * u ∈ algPow F A 3 := by
    have heq : v * u = w₃ := by
      dsimp [v, elemPow] at hμ ⊢; rw [sub_mul, smul_mul_assoc, ← hμ, add_sub_cancel_left]
    rwa [heq]
  have hstep : ∀ k : ℕ,
      algPow F A (k + 2) ≤ Submodule.span F {elemPow u (k + 1)} ⊔ algPow F A (k + 1 + 2) :=
    fun k ↦ by
      induction k with
      | zero => exact hsup2.symm.le
      | succ k ih =>
        rw [algPow_succ_eq_top_mul (by omega), ← algPow_one F A]
        refine submoduleMul_le fun a ha b hb ↦ ?_
        rw [← hsup1] at ha; rcases mem_span_singleton_sup_iff.mp ha with ⟨c₁, y, hy, rfl⟩
        rcases mem_span_singleton_sup_iff.mp hy with ⟨c₂, a₂, ha₂, rfl⟩
        rcases mem_span_singleton_sup_iff.mp (ih hb) with ⟨d, b₂, hb₂, rfl⟩
        have heq : (c₁ • v + (c₂ • u + a₂)) * (d • elemPow u (k + 1) + b₂) =
            (c₂ * d) • elemPow u (k + 2) + ((c₁ * d) • ((v * u) * elemPow u k) +
              ((c₁ • v + c₂ • u) * b₂ + a₂ * (d • elemPow u (k + 1) + b₂))) := by
          rw [show c₁ • v + (c₂ • u + a₂) = (c₁ • v + c₂ • u) + a₂ by abel, add_mul,
            mul_add (c₁ • v + c₂ • u), add_mul (c₁ • v), elemPow_succ u (k + 1), elemPow_succ u k]
          simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, mul_comm d]; abel
        rw [heq]; exact Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨c₂ * d, rfl⟩)
          (Submodule.add_mem _ (Submodule.smul_mem _ _
            (mul_mem_algPow hvu (elemPow_mem_algPow u k)))
            (Submodule.add_mem _ (mul_mem_algPow (top_mem_algPow_one _) hb₂)
              (mul_mem_algPow ha₂ hb)))
  have hbot : algPow F A n = ⊥ :=
    Submodule.finrank_eq_zero.mp (by simpa using hA.2 n (by omega) le_rfl)
  have hpow_zero : ∀ k : ℕ, n - 1 ≤ k → elemPow u k = 0 := fun k hk ↦ by
    have hmem : elemPow u k ∈ algPow F A n :=
      algPow_antitone (by omega) (by omega : n ≤ k + 1) (elemPow_mem_algPow u k)
    rwa [hbot, Submodule.mem_bot] at hmem
  have halg2_span :
      algPow F A 2 ≤ Submodule.span F (Set.range fun j : Fin (n - 2) ↦ elemPow u (j.1 + 1)) := by
    have hc := algPow_le_span_range_sup (fun k ↦ elemPow u (k + 1)) 2 hstep (n - 2)
    rw [show (n - 2) + 2 = n by omega, hbot, sup_bot_eq] at hc; exact hc
  obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp
    (halg2_span (algPow_antitone (by omega) (by omega) hvu))
  let en : A := v - ∑ j : Fin (n - 2), β j • elemPow u j.1
  have hen_u : en * u = 0 := by
    dsimp [en]; rw [sub_mul, Finset.sum_mul]
    have hsum : ∑ j : Fin (n - 2), β j • elemPow u j.1 * u =
        ∑ j : Fin (n - 2), β j • elemPow u (j.1 + 1) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [smul_mul_assoc, elemPow_mul_self]
    rw [hsum, hβ, sub_self]
  have hen_pow : ∀ k : ℕ, en * elemPow u k = 0 := fun k ↦ by
    induction k with
    | zero => exact hen_u
    | succ k _ => rw [elemPow_succ, ← mul_assoc, hen_u, zero_mul]
  let f : Fin n → A := fun i ↦ if i.1 + 1 < n then elemPow u i.1 else en
  have hf_lt : ∀ {i : Fin n}, i.1 + 1 < n → f i = elemPow u i.1 := fun h ↦ by simp [f, h]
  have hf_last : f ⟨n - 1, by omega⟩ = en := by dsimp [f]; rw [ite_eq_right_iff]; intro; omega
  have hpow_mem_f : ∀ k < n - 1, elemPow u k ∈ Submodule.span F (Set.range f) := fun k hk ↦ by
    rw [← hf_lt (i := ⟨k, by omega⟩) (by dsimp; omega)]
    exact Submodule.subset_span ⟨⟨k, by omega⟩, rfl⟩
  have hen_mem_f : en ∈ Submodule.span F (Set.range f) := by
    rw [← hf_last]; exact Submodule.subset_span ⟨⟨n - 1, by omega⟩, rfl⟩
  have hv_mem_f : v ∈ Submodule.span F (Set.range f) := by
    rw [show v = en + ∑ j : Fin (n - 2), β j • elemPow u j.1 from (sub_add_cancel _ _).symm]
    exact Submodule.add_mem _ hen_mem_f
      (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hpow_mem_f j.1 (by omega)))
  have htop_f : (⊤ : Submodule F A) ≤ Submodule.span F (Set.range f) := by
    rw [← algPow_one F A, ← hsup1]
    refine sup_le ((Submodule.span_singleton_le_iff_mem v _).mpr hv_mem_f) (sup_le ?_ ?_)
    · exact (Submodule.span_singleton_le_iff_mem u _).mpr (hpow_mem_f 0 (by omega))
    · refine halg2_span.trans (Submodule.span_le.mpr ?_)
      rintro _ ⟨j, rfl⟩; exact hpow_mem_f (j.1 + 1) (by omega)
  let bA : Module.Basis (Fin n) F A := basisOfTopLeSpanOfCardEqFinrank f htop_f (by simp [hA.1])
  have hbA : ∀ i : Fin n, bA i = f i := congrFun (coe_basisOfTopLeSpanOfCardEqFinrank _ htop_f _)
  let e0 : A ≃ₗ[F] Mu0 F n := bA.equiv (Mu0.basis F n) (Equiv.refl (Fin n))
  have he0_b : ∀ i : Fin n, e0 (bA i) = Mu0.e F n i := fun i ↦ by simp [e0]
  have hz_span : ∀ z ∈ algPow F A 2, z * u = 0 → ∃ c : F, z = c • elemPow u (n - 2) := by
    intro z hz2 hzu
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp (halg2_span hz2)
    have hcz : ∑ j : Fin (n - 2), c j • elemPow u (j.1 + 2) = 0 := by
      rw [← hzu, ← hc, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_mul_assoc, elemPow_mul_self]
    have hcz_zero : ∀ j : Fin (n - 2), j.1 < n - 3 → c j = 0 := fun j hj ↦ by
      have hcoord := congrArg (fun w : A ↦ (e0 w).coords ⟨j.1 + 2, by omega⟩) hcz
      simp only [map_sum, map_smul, Mu0.sum_coords, Mu0.smul_coords, Pi.smul_apply, smul_eq_mul,
        map_zero, Mu0.zero_coords, Pi.zero_apply] at hcoord
      rw [Finset.sum_eq_single j] at hcoord
      · rw [show elemPow u (j.1 + 2) = bA ⟨j.1 + 2, by omega⟩ by rw [hbA, hf_lt (by dsimp; omega)]]
          at hcoord
        simpa [he0_b, Mu0.e_coords] using hcoord
      · intro r _ hrne; by_cases hr : r.1 < n - 3
        · have hrb : elemPow u (r.1 + 2) = bA ⟨r.1 + 2, by omega⟩ := by
            rw [hbA, hf_lt (by dsimp; omega)]
          have hne_fin : (⟨j.1 + 2, by omega⟩ : Fin n) ≠ ⟨r.1 + 2, by omega⟩ := fun h ↦
            hrne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)).symm
          simp [hrb, he0_b, Mu0.e_coords, hne_fin]
        · simp [hpow_zero (r.1 + 2) (by omega)]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    refine ⟨c ⟨n - 3, by omega⟩, ?_⟩; rw [← hc, Finset.sum_eq_single ⟨n - 3, by omega⟩]
    · dsimp; congr 2; omega
    · intro j _ hjne; rw [hcz_zero j (by by_contra!; apply hjne; ext; dsimp; omega), zero_smul]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  obtain ⟨α, hα⟩ := hz_span (u * en) (mul_mem_algPow hu1 (top_mem_algPow_one en))
    (by rw [mul_assoc, hen_u, mul_zero])
  obtain ⟨γ, hγ⟩ := hz_span (en * en) (mul_mem_algPow (top_mem_algPow_one en)
    (top_mem_algPow_one en)) (by rw [mul_assoc, hen_u, mul_zero])
  let eLin : A ≃ₗ[F] FiliformModel F n α γ :=
    bA.equiv (FiliformModel.basis F n α γ) (Equiv.refl (Fin n))
  have heLin_b : ∀ i : Fin n, eLin (bA i) = FiliformModel.e F n α γ i := fun i ↦ by simp [eLin]
  refine ⟨α, γ, ⟨nonUnitalAlgEquivOfLinearEquiv eLin (map_mul_of_basis bA eLin fun i j ↦ ?_)⟩⟩
  rw [heLin_b, heLin_b]; by_cases hi : i.1 + 1 < n
  · by_cases hj : j.1 + 1 < n
    · rw [hbA i, hbA j, hf_lt hi, hf_lt hj, elemPow_add]; by_cases hij : i.1 + j.1 + 2 < n
      · rw [FiliformModel.e_mul_e_of_lt hij,
          ← hf_lt (i := ⟨i.1 + j.1 + 1, by omega⟩) (by dsimp; omega), ← hbA, heLin_b]
      · rw [FiliformModel.e_mul_e_of_ge hj (by omega), hpow_zero _ (by omega), map_zero]
    · rw [show j = ⟨n - 1, by omega⟩ from Fin.ext (by dsimp; omega), hbA i, hf_lt hi, hbA, hf_last]
      by_cases hi0 : i.1 = 0
      · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, elemPow_zero, hα,
          FiliformModel.e_zero_mul_e_last (by omega), map_smul,
          ← hf_lt (i := ⟨n - 2, by omega⟩) (by dsimp; omega), ← hbA, heLin_b]
      · obtain ⟨m, hm⟩ : ∃ m : ℕ, i.1 = m + 1 := ⟨i.1 - 1, by omega⟩
        have hzero : elemPow u i.1 * en = 0 := by
          rw [hm, ← elemPow_mul_self, mul_assoc, hα, mul_smul_comm, elemPow_add,
            hpow_zero _ (by omega), smul_zero]
        rw [hzero, map_zero, FiliformModel.e_mul_e_last_of_pos (by omega) hi]
  · rw [show i = ⟨n - 1, by omega⟩ from Fin.ext (by dsimp; omega), hbA, hf_last]
    by_cases hj : j.1 + 1 < n
    · rw [hbA j, hf_lt hj, hen_pow, map_zero, FiliformModel.e_last_mul_e_of_lt hj]
    · rw [show j = ⟨n - 1, by omega⟩ from Fin.ext (by dsimp; omega), hbA, hf_last, hγ,
        FiliformModel.e_last_mul_e_last (by omega), map_smul,
        ← hf_lt (i := ⟨n - 2, by omega⟩) (by dsimp; omega), ← hbA, heLin_b]
private def filiformModelScaleEquiv {F : Type*} [Field F] {n : ℕ} (hn : 3 < n)
    {α γ α' γ' s t : F} (hs : s ≠ 0) (ht : t ≠ 0)
    (hα : s * t * α = α' * s ^ (n - 1)) (hγ : t ^ 2 * γ = γ' * s ^ (n - 1)) :
    FiliformModel F n α' γ' ≃ₙₐ[F] FiliformModel F n α γ := by
  let sc : Fin n → F := fun k ↦ if k.1 + 1 < n then s ^ (k.1 + 1) else t
  have hsc_ne : ∀ k : Fin n, sc k ≠ 0 := fun k ↦ by
    dsimp [sc]; split_ifs; exacts [pow_ne_zero _ hs, ht]
  let eLin : FiliformModel F n α' γ' ≃ₗ[F] FiliformModel F n α γ :=
    { toFun := fun x ↦ ⟨fun k ↦ sc k * x.coords k⟩,
      invFun := fun y ↦ ⟨fun k ↦ (sc k)⁻¹ * y.coords k⟩
      left_inv := fun x ↦ by ext k; dsimp; rw [← mul_assoc, inv_mul_cancel₀ (hsc_ne k), one_mul]
      right_inv := fun y ↦ by ext k; dsimp; rw [← mul_assoc, mul_inv_cancel₀ (hsc_ne k), one_mul]
      map_add' := fun x y ↦ by ext k; dsimp; exact mul_add _ _ _
      map_smul' := fun c x ↦ by ext k; dsimp; exact mul_left_comm _ _ _ }
  refine nonUnitalAlgEquivOfLinearEquiv eLin fun x y ↦ ?_
  ext k; change sc k * (x * y).coords k = (eLin x * eLin y).coords k
  rw [FiliformModel.mul_coords, FiliformModel.mul_coords, mul_add]; congr 1
  · split_ifs with hk
    · have hsc_k : sc k = s ^ (k.1 + 1) := by simp [sc, hk]
      rw [hsc_k, Finset.mul_sum]; refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.mem_filter] at hp
      have hp1 : sc p.1 = s ^ (p.1.1 + 1) := by simp [sc, show p.1.1 + 1 < n by omega]
      have hp2 : sc p.2 = s ^ (p.2.1 + 1) := by simp [sc, show p.2.1 + 1 < n by omega]
      dsimp [eLin]; rw [hp1, hp2, show k.1 + 1 = (p.1.1 + 1) + (p.2.1 + 1) by omega, pow_add]; ring
    · exact mul_zero _
  · split_ifs with hk
    · have hsc_k : sc k = s ^ (n - 1) := by
        dsimp [sc]; rw [ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim]; congr 1; omega
      have hsc_0 : sc ⟨0, by omega⟩ = s := by
        dsimp [sc]; rw [ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim, pow_one]
      have hsc_last : sc ⟨n - 1, by omega⟩ = t := by
        dsimp [sc]; rw [ite_eq_right_iff.mpr fun h ↦ by omega]
      dsimp [eLin]; rw [hsc_k, hsc_0, hsc_last]
      calc s ^ (n - 1) * (α' * x.coords ⟨0, by omega⟩ * y.coords ⟨n - 1, by omega⟩ +
              γ' * x.coords ⟨n - 1, by omega⟩ * y.coords ⟨n - 1, by omega⟩)
          = (α' * s ^ (n - 1)) * x.coords ⟨0, by omega⟩ * y.coords ⟨n - 1, by omega⟩ +
              (γ' * s ^ (n - 1)) * x.coords ⟨n - 1, by omega⟩ * y.coords ⟨n - 1, by omega⟩ := by
            ring
        _ = α * (s * x.coords ⟨0, by omega⟩) * (t * y.coords ⟨n - 1, by omega⟩) +
              γ * (t * x.coords ⟨n - 1, by omega⟩) * (t * y.coords ⟨n - 1, by omega⟩) := by
            rw [← hα, ← hγ]; ring
    · exact mul_zero _
/-- **Theorem 1.2** (`\label{2.2}`, `main.tex`, lines 142–149): For $n > 3$, every
$n$-dimensional filiform associative algebra over an algebraically closed field $F$ is
isomorphic to $\mu_{1,1}$, $\mu_{1,2}$, $\mu_{1,3}$, or $\mu_{1,4}$ (generalizing the
characteristic-zero hypothesis of `main.tex:142-149`). -/
theorem filiform_classification {F A : Type*} [Field F] [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] [FiniteDimensional F A] {n : ℕ} (hn : 3 < n)
    [IsAlgClosed F] (hA : IsFiliform F A n) :
    Nonempty (A ≃ₙₐ[F] Mu11 F n) ∨ Nonempty (A ≃ₙₐ[F] Mu12 F n) ∨
      Nonempty (A ≃ₙₐ[F] Mu13 F n) ∨ Nonempty (A ≃ₙₐ[F] Mu14 F n) := by
  obtain ⟨α, γ, ⟨e⟩⟩ := exists_filiformModel_equiv hn hA
  by_cases hα : α = 0
  · subst hα; by_cases hγ : γ = 0
    · subst hγ; exact Or.inl ⟨e⟩
    · obtain ⟨t, ht2⟩ := IsAlgClosed.exists_pow_nat_eq (γ⁻¹) (by decide : 0 < 2)
      have ht : t ≠ 0 := by
        rintro rfl; rw [zero_pow (by decide)] at ht2; exact inv_ne_zero hγ ht2.symm
      have hsc := filiformModelScaleEquiv hn (α := 0) (γ := γ) (α' := 0) (γ' := 1)
        one_ne_zero ht (by ring) (by rw [ht2, inv_mul_cancel₀ hγ, one_pow, mul_one])
      exact Or.inr (Or.inl ⟨e.trans hsc.symm⟩)
  · by_cases hγ : γ = 0
    · subst hγ
      have hsc := filiformModelScaleEquiv hn (α := α) (γ := 0) (α' := 1) (γ' := 0)
        one_ne_zero (inv_ne_zero hα)
        (by rw [one_mul, inv_mul_cancel₀ hα, one_pow, mul_one]) (by ring)
      exact Or.inr (Or.inr (Or.inl ⟨e.trans hsc.symm⟩))
    · obtain ⟨s, hs_pow⟩ := IsAlgClosed.exists_pow_nat_eq (α ^ 2 * γ⁻¹) (by omega : 0 < n - 3)
      have hs : s ≠ 0 := by
        rintro rfl; rw [zero_pow (by omega)] at hs_pow
        exact mul_ne_zero (pow_ne_zero 2 hα) (inv_ne_zero hγ) hs_pow.symm
      let t : F := α * γ⁻¹ * s
      have ht : t ≠ 0 := mul_ne_zero (mul_ne_zero hα (inv_ne_zero hγ)) hs
      have hpow_split : s ^ (n - 1) = α ^ 2 * γ⁻¹ * s ^ 2 := by
        rw [show n - 1 = (n - 3) + 2 by omega, pow_add, hs_pow]
      have hα_eq : s * t * α = 1 * s ^ (n - 1) := by rw [one_mul, hpow_split]; dsimp [t]; ring
      have hγ_eq : t ^ 2 * γ = 1 * s ^ (n - 1) := by
        rw [one_mul, hpow_split]; dsimp [t]
        calc (α * γ⁻¹ * s) ^ 2 * γ = α ^ 2 * (γ⁻¹ * (γ⁻¹ * γ)) * s ^ 2 := by ring
          _ = α ^ 2 * γ⁻¹ * s ^ 2 := by rw [inv_mul_cancel₀ hγ, mul_one]
      have hsc := filiformModelScaleEquiv hn (α := α) (γ := γ) (α' := 1) (γ' := 1) hs ht hα_eq hγ_eq
      exact Or.inr (Or.inr (Or.inr ⟨e.trans hsc.symm⟩))
end FiliformClassification
end Papers.arxiv_2305_13720
