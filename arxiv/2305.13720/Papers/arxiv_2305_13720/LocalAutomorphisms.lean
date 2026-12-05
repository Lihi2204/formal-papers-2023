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
public import Papers.arxiv_2305_13720.Automorphisms
/-! # Local Automorphisms of Null-Filiform and Filiform Associative Algebras (`arXiv:2305.13720v1`)
Section 3 (`main.tex`, lines 297–677): Theorems 3.1–3.5, Remark 3.6, and errata counterexamples. -/
public section
namespace Papers.arxiv_2305_13720
/-! ### 1. Matrix of a Linear Endomorphism and Homogeneous Polynomial System Solver -/
variable {R F : Type*} [CommRing R] [Field F] {n : ℕ} {α γ : F}
/-- Matrix of a linear endomorphism $\Phi : \mu_0 \to \mu_0$ (`main.tex`, lines 329–353). -/
def mu0Matrix (Φ : Mu0 R n →ₗ[R] Mu0 R n) : Matrix (Fin n) (Fin n) R := Matrix.of fun i j ↦ (Φ
    (Mu0.e R n j)).coords i
@[simp] theorem mu0Matrix_apply (Φ : Mu0 R n →ₗ[R] Mu0 R n) (i j : Fin n) : mu0Matrix Φ i j = (Φ
    (Mu0.e R n j)).coords i := by rfl
theorem mu0_map_coords_eq_sum_mu0Matrix (Φ : Mu0 R n →ₗ[R] Mu0 R n) (x : Mu0 R n) (i : Fin n) : (Φ
    x).coords i = ∑ j : Fin n, mu0Matrix Φ i j * x.coords j := by
  (conv_lhs => rw [Mu0.eq_sum_coords_smul_e x]); simp [map_sum, map_smul, mu0Matrix_apply, mul_comm]
/-- Matrix of a linear endomorphism $\Phi$ of `FiliformModel R n α γ` (`main.tex:427-449`). -/
def filiformMatrix {α γ : R} (Φ : FiliformModel R n α γ →ₗ[R] FiliformModel R n α γ) : Matrix (Fin
    n) (Fin n) R := Matrix.of fun i j ↦ (Φ (FiliformModel.e R n α γ j)).coords i
@[simp] theorem filiformMatrix_apply {α γ : R} (Φ : FiliformModel R n α γ →ₗ[R] FiliformModel R n α
    γ) (i j : Fin n) : filiformMatrix Φ i j = (Φ (FiliformModel.e R n α γ j)).coords i := by rfl
theorem filiform_map_coords_eq_sum_filiformMatrix {α γ : R} (Φ : FiliformModel R n α γ →ₗ[R]
    FiliformModel R n α γ) (x : FiliformModel R n α γ) (i : Fin n) : (Φ x).coords i = ∑ j : Fin n,
    filiformMatrix Φ i j * x.coords j := by
  (conv_lhs => rw [FiliformModel.eq_sum_coords_smul_e x]); simp [map_sum, map_smul, mul_comm]
/-- Locality: `homPolyCoeff a m k` depends only on `a s` for `s.1 + m ≤ k.1 + 1`. -/
theorem homPolyCoeff_congr_lt {a a' : Fin n → R} {m : ℕ} {k : Fin n} (h : ∀ s : Fin n, s.1 + m ≤ k.1
    + 1 → a s = a' s) : homPolyCoeff a m k = homPolyCoeff a' m k := by
  rw [homPolyCoeff_def, homPolyCoeff_def]; refine Finset.sum_congr rfl fun κ hκ ↦ Finset.prod_congr
    rfl fun r _ ↦ h (κ r) ?_; have hsum : (∑ r' : Fin m, (κ r').1) + m = k.1 + 1 :=
    (by simpa [Finset.sum_add_distrib] using (Finset.mem_filter.mp hκ).2); have hle : (κ r).1 ≤ ∑ r'
    : Fin m, (κ r').1 := Finset.single_le_sum (f := fun r' : Fin m ↦ (κ r').1) (fun _ _ ↦
    Nat.zero_le _) (Finset.mem_univ r); omega
local notation "hPC" => homPolyCoeff
local notation "hPC_zero" => homPolyCoeff_eq_zero_of_lt
local notation "hPC_diag" => homPolyCoeff_diag
local notation "fMat" => filiformMatrix
local notation "fMat_app" => filiformMatrix_apply
local notation "fMat_sum" => filiform_map_coords_eq_sum_filiformMatrix
local notation "fEnd" => filiformEndOfParams
local notation "fAut" => filiformAutomorphismOfParams
local notation "FMod" => FiliformModel
local notation "fE" => FiliformModel.e
local notation "fAdd_c" => FiliformModel.add_coords
local notation "upd" => Function.update
local notation "upd_ne" => Function.update_of_ne
local notation "ne_val" => Fin.ne_of_val_ne
local notation "toLE" => nonUnitalAlgEquivToLinearEquiv
local notation "ite_r" => ite_eq_right_iff.mpr
private abbrev i0 {n : ℕ} (hn : 3 < n) : Fin n := ⟨0, by omega⟩
private abbrev iL {n : ℕ} (hn : 3 < n) : Fin n := ⟨n - 1, by omega⟩
private abbrev IsFilUp (Φ : FMod F n α γ →ₗ[F] FMod F n α γ) : Prop := ∀ i j : Fin n, i.1 < j.1 →
    j.1 + 1 < n → fMat Φ i j = 0
private abbrev IsFilRow (hn : 3 < n) (Φ : FMod F n α γ →ₗ[F] FMod F n α γ) : Prop := ∀ j : Fin n,
    0 < j.1 → j.1 + 1 < n → fMat Φ (iL hn) j = 0
private abbrev IsFilCol3 (hn : 3 < n) (Φ : FMod F n α γ →ₗ[F] FMod F n α γ) : Prop := ∀ i : Fin n,
    i.1 + 3 < n → fMat Φ i (iL hn) = 0
/-- Leading-term isolation for `homPolyCoeff` when $m \ge 1$, $d \ge 1$, and $k.1 + 1 = m + d$. -/
theorem homPolyCoeff_update_eq [NeZero n] [DecidableEq (Fin n)] (a : Fin n → R) (v : R) {m d : ℕ}
    (hm : 1 ≤ m) (hd1 : 1 ≤ d) (hdk : d < n) {k : Fin n} (hk : k.1 + 1 = m + d) : hPC (upd a ⟨d,
    hdk⟩ v) m k = (m : R) * a 0 ^ (m - 1) * v + hPC (upd a ⟨d, hdk⟩ 0) m k := by
  induction m, hm using Nat.le_induction generalizing k with
  | base => rw [show k = ⟨d, hdk⟩ from Fin.ext (by dsimp; omega)]; simp [homPolyCoeff_one]
  | succ m hm ih =>
    let a_v := upd a ⟨d, hdk⟩ v; let a_0 := upd a ⟨d, hdk⟩ 0; have h0_ne : (0 : Fin n) ≠ ⟨d, hdk⟩ :=
      ne_val (by dsimp; omega); have ha_v0 : a_v 0 = a 0 := upd_ne h0_ne _ _; have ha_00 : a_0 0 = a
      0 := upd_ne h0_ne _ _; suffices hdiff : hPC a_v (m + 1) k - hPC a_0 (m + 1) k = ((m + 1 : ℕ) :
      R) * a 0 ^ m * v from (by rw [Nat.add_sub_cancel]; linear_combination hdiff); rw
      [homPolyCoeff_succ a_v hm k, homPolyCoeff_succ a_0 hm k, ← Finset.sum_sub_distrib]; let p₁ :
      Fin n × Fin n := (⟨d, hdk⟩, ⟨m - 1, by omega⟩); let p₂ : Fin n × Fin n := (0,
      ⟨m + d - 1, by omega⟩); have hp₁ : p₁ ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1.1 +
      p.2.1 + 1 = k.1) := (by simp only [p₁, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
    have hp₂ : p₂ ∈ (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1.1 + p.2.1 + 1 = k.1)).erase p₁
      := (by rw [Finset.mem_erase, Finset.mem_filter]; refine ⟨fun h ↦ h0_ne (congrArg Prod.fst h),
        Finset.mem_univ _, ?_⟩; change 0 + (m + d - 1) + 1 = k.1; omega); rw [← Finset.insert_erase
      hp₁, Finset.sum_insert (Finset.notMem_erase _ _), Finset.sum_eq_single p₂ (fun p hp hne₂ ↦ ?_)
      (fun h ↦ (h hp₂).elim)]
    · have hdiag : hPC a_v m ⟨m - 1, by omega⟩ = a 0 ^ m := (by
        have hd := hPC_diag a_v ⟨m - 1, by omega⟩; dsimp at hd; rwa [show m - 1 + 1 = m by omega,
          ha_v0] at hd); have hih := ih (k := ⟨m + d - 1, by omega⟩) (by dsimp; omega); have
        hp1_eval : a_v p₁.1 * hPC a_v m p₁.2 - a_0 p₁.1 * hPC a_0 m p₁.2 = v * a 0 ^ m := (by
        dsimp [p₁, a_v, a_0]; rw [Function.update_self, Function.update_self, zero_mul, sub_zero,
          hdiag]); have hp2_eval : a_v p₂.1 * hPC a_v m p₂.2 - a_0 p₂.1 * hPC a_0 m p₂.2 = a 0 *
        ((m : R) * a 0 ^ (m - 1) * v) := (by
        dsimp [p₂]; rw [ha_v0, ha_00, ← mul_sub, hih, add_sub_cancel_right]); rw [hp1_eval,
        hp2_eval]; have hpow : a 0 * a 0 ^ (m - 1) = a 0 ^ m :=
        (by rw [← pow_succ', Nat.sub_add_cancel hm]); push_cast; linear_combination (m : R) * v *
        hpow
    · rw [Finset.mem_erase, Finset.mem_filter] at hp; rcases hp with ⟨hne₁, _, hpsum⟩; by_cases hlt
        : p.2.1 + 1 < m <;> [rw [hPC_zero a_v hlt, hPC_zero a_0 hlt, mul_zero, mul_zero, sub_self];
        skip]
      have hp1_ne : p.1 ≠ ⟨d, hdk⟩ := fun h1 ↦ hne₁ <| Prod.ext h1 <| Fin.ext (by
        have := congrArg Fin.val h1; dsimp [p₁] at this ⊢; omega); have hp1_lt : p.1.1 < d := (by
        have : p.1.1 ≠ d := fun h ↦ hp1_ne (Fin.ext h); omega); have hp1_0 : p.1.1 ≠ 0 := fun h0 ↦
        hne₂ <| Prod.ext (Fin.ext h0) <| Fin.ext (by dsimp [p₂]; omega); have hcongr : hPC a_v m p.2
        = hPC a_0 m p.2 := homPolyCoeff_congr_lt fun s hs ↦ (by
        have hs_ne : s ≠ ⟨d, hdk⟩ := ne_val (by dsimp; omega); simp [a_v, a_0, upd_ne hs_ne]); rw [
        show a_v p.1 = a_0 p.1 by simp [a_v, a_0, upd_ne hp1_ne], hcongr, sub_self]
/-- Inductive polynomial system solver over `[Field F] [CharZero F]` (`main.tex:387-398`). -/
theorem exists_homPolyCoeff_solution [NeZero n] [CharZero F] {m₀ : Fin n} (x : Fin n → F) (hx_lt : ∀
    s : Fin n, s.1 < m₀.1 → x s = 0) (hxm₀ : x m₀ ≠ 0) {a₀ : F} (ha₀ : a₀ ≠ 0) (a_tail T : Fin n →
    F) (hTm₀ : T m₀ = x m₀ * a₀ ^ (m₀.1 + 1)) (K : ℕ) (hK : m₀.1 + K < n) : ∃ a : Fin n → F, a 0 =
    a₀ ∧ (∀ s : Fin n, K < s.1 → a s = a_tail s) ∧ ∀ i : Fin n, m₀.1 ≤ i.1 → i.1 ≤ m₀.1 + K → ∑ j :
    Fin n, x j * hPC a (j.1 + 1) i = T i := by
  induction K with
  | zero =>
    let a := upd a_tail 0 a₀; refine ⟨a, Function.update_self _ _ _, fun s hs ↦ upd_ne (ne_val
      (by dsimp; omega)) _ _, fun i hi1 hi2 ↦ ?_⟩; rw [show i = m₀ from Fin.ext (by omega), hTm₀,
      Finset.sum_eq_single m₀ (fun j _ hne ↦ ?_) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    · rw [hPC_diag a m₀]; dsimp [a]; rw [Function.update_self]
    · rcases Nat.lt_trichotomy j.1 m₀.1 with hlt | heq | hgt <;> [rw [hx_lt j hlt, zero_mul]; exact
        (hne (Fin.ext heq)).elim; rw [hPC_zero a (by omega), mul_zero]]
  | succ K ih =>
    obtain ⟨a, ha0, hatail, hsol⟩ := ih (by omega); let d := K + 1; have hd1 : 1 ≤ d :=
      Nat.le_add_left 1 K; have hdn : d < n := (by omega); let i_top : Fin n := ⟨m₀.1 + d, hK⟩; let
      a_z := upd a ⟨d, hdn⟩ 0; let S₀ : F := ∑ j : Fin n, x j * hPC a_z (j.1 + 1) i_top; let c : F
      := x m₀ * ((m₀.1 + 1 : ℕ) : F) * a₀ ^ m₀.1; have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero hxm₀
      (Nat.cast_ne_zero.mpr (by omega))) (pow_ne_zero m₀.1 ha₀); let v : F := c⁻¹ * (T i_top - S₀);
      let a' := upd a ⟨d, hdn⟩ v; have ha'0 : a' 0 = a₀ := (by dsimp [a']; rw [upd_ne (ne_val
      (by dsimp; omega)), ha0]); refine ⟨a', ha'0, fun s hs ↦ ?_, fun i hi1 hi2 ↦ ?_⟩
    · dsimp [a']; rw [upd_ne (ne_val (by dsimp; omega))]; exact hatail s (by omega)
    · by_cases hi_lt : i.1 ≤ m₀.1 + K
      · rw [← hsol i hi1 hi_lt]; refine Finset.sum_congr rfl fun j _ ↦ ?_; by_cases hj : j.1 < m₀.1
          <;> [rw [hx_lt j hj, zero_mul, zero_mul];
            (congr 1; exact homPolyCoeff_congr_lt fun s hs ↦ upd_ne (ne_val (by dsimp; omega)) _ _)]
      · rw [show i = i_top from Fin.ext (by dsimp [i_top]; omega)]; have hdiff : (∑ j : Fin n, x j *
          hPC a' (j.1 + 1) i_top) - S₀ = c * v := by
          dsimp [S₀]; rw [← Finset.sum_sub_distrib, Finset.sum_eq_single m₀ (fun j _ hne ↦ ?_) (fun
            h ↦ (h (Finset.mem_univ _)).elim)]
          · have hupd := homPolyCoeff_update_eq a v (m := m₀.1 + 1) (d := d) (by omega) hd1 hdn (k
              := i_top) (by dsimp [i_top]; omega); change x m₀ * hPC a' (m₀.1 + 1) i_top - x m₀ *
              hPC a_z (m₀.1 + 1) i_top = c * v; rw [hupd, ha0, Nat.add_sub_cancel]; dsimp [c]; ring
          · rcases Nat.lt_trichotomy j.1 m₀.1 with hlt | heq | hgt <;> [rw [hx_lt j hlt, zero_mul,
              zero_mul, sub_self]; exact (hne (Fin.ext heq)).elim; rw [homPolyCoeff_congr_lt
              (a := a') (a' := a_z) (fun s hs ↦ by
                have hne_d : s ≠ ⟨d, hdn⟩ := ne_val (by dsimp [i_top] at hs ⊢; omega)
                simp [a', a_z, upd_ne hne_d]), sub_self]]
        rw [mul_inv_cancel_left₀ hc (T i_top - S₀)] at hdiff; exact (sub_eq_iff_eq_add.mp
          hdiff).trans (sub_add_cancel _ _)
/-! ### 2. Theorem 3.1: Local Automorphisms of $\mu_0$ -/
/-- Matrix condition for local automorphisms of $\mu_0$ (`main.tex`, Theorem 3.1). -/
def IsMu0LocalAutMatrix (B : Matrix (Fin n) (Fin n) F) : Prop := (∀ i j : Fin n, i.1 < j.1 → B i j =
    0) ∧ ∀ k : Fin n, B k k ≠ 0
private lemma exists_first_nonzero {m : ℕ} {x : Fin n → F} (hne : ∃ j : Fin n, j.1 < m ∧ x j ≠ 0) :
    ∃ m₀ : Fin n, m₀.1 < m ∧ x m₀ ≠ 0 ∧ ∀ s : Fin n, s.1 < m₀.1 → x s = 0 := by classical
  let P : ℕ → Prop := fun k ↦ ∃ hk : k < n, k < m ∧ x ⟨k, hk⟩ ≠ 0; have hP : ∃ k, P k :=
    (by rcases hne with ⟨j, hjm, hj⟩; exact ⟨j.1, j.2, hjm, hj⟩); obtain ⟨hk₀n, hk₀m, hxk₀⟩ :=
    Nat.find_spec hP; refine ⟨⟨Nat.find hP, hk₀n⟩, hk₀m, hxk₀, fun s hs ↦ ?_⟩; dsimp at hs
  by_contra hxs; exact Nat.find_min hP hs ⟨s.2, by omega, hxs⟩
private lemma algClosed_pow_ne_zero [IsAlgClosed F] {c : F} (hc : c ≠ 0) {m : ℕ} (hm : 0 < m) : ∃ a₀
    : F, a₀ ≠ 0 ∧ a₀ ^ m = c := by
  obtain ⟨a₀, h⟩ := IsAlgClosed.exists_pow_nat_eq c hm; refine ⟨a₀, fun h0 ↦ hc ?_, h⟩; rw [← h, h0,
    zero_pow (by omega)]
private lemma mu0_localAut_of_diag_pow [CharZero F] (Φ : Mu0 F n →ₗ[F] Mu0 F n) (hlow : ∀ i j : Fin
    n, i.1 < j.1 → mu0Matrix Φ i j = 0) (hpow : ∀ k : Fin n, ∃ a₀ : F, a₀ ≠ 0 ∧ a₀ ^ (k.1 + 1) =
    mu0Matrix Φ k k) : IsLocalAutomorphism F (Mu0 F n) Φ := by
  rw [isLocalAutomorphism_iff]; intro x; rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨NonUnitalAlgEquiv.refl F (Mu0 F 0), ?_⟩; ext i; exact Fin.elim0 i
  · have : NeZero n := ⟨by omega⟩; by_cases hne : ∃ j : Fin n, j.1 < n ∧ x.coords j ≠ 0
    · obtain ⟨m₀, _, hxm₀, hx_lt⟩ := exists_first_nonzero hne; obtain ⟨a₀, ha₀, ha₀_pow⟩ := hpow m₀
      have hTm₀ : (Φ x).coords m₀ = x.coords m₀ * a₀ ^ (m₀.1 + 1) := (by
        rw [mu0_map_coords_eq_sum_mu0Matrix, Finset.sum_eq_single m₀ (fun j _ hne ↦ ?_) (fun h ↦ (h
          (Finset.mem_univ _)).elim), ← ha₀_pow, mul_comm]; rcases Nat.lt_trichotomy j.1 m₀.1 with
          hlt | heq | hgt <;> [rw [hx_lt j hlt, mul_zero]; exact (hne (Fin.ext heq)).elim; rw [hlow
          m₀ j hgt, zero_mul]]); obtain ⟨a, ha0, _, hsol⟩ := exists_homPolyCoeff_solution x.coords
        hx_lt hxm₀ ha₀ 0 (Φ x).coords hTm₀ (n - 1 - m₀.1) (by omega); refine
        ⟨mu0AutomorphismOfCoeffs a (by rwa [ha0]), ?_⟩; ext i; rw [mu0AutomorphismOfCoeffs_apply,
        mu0EndOfCoeffs_coords]; by_cases hi : i.1 < m₀.1
      · have hL : (Φ x).coords i = 0 := (by
          rw [mu0_map_coords_eq_sum_mu0Matrix]; refine Finset.sum_eq_zero fun j _ ↦ ?_; by_cases hj
            : j.1 ≤ i.1 <;> [rw [hx_lt j (by omega), mul_zero]; rw [hlow i j (by omega), zero_mul]])
        have hR : ∑ j : Fin n, x.coords j * hPC a (j.1 + 1) i = 0 := (by
          refine Finset.sum_eq_zero fun j _ ↦ ?_; by_cases hj : j.1 < m₀.1 <;> [rw [hx_lt j hj,
            zero_mul]; rw [hPC_zero a (by omega), mul_zero]]); rw [hL, hR]
      · exact (hsol i (by omega) (by omega)).symm
    · have hx0 : x = 0 := (by ext j; by_contra hj; exact hne ⟨j, j.2, hj⟩); subst hx0; exact
        ⟨NonUnitalAlgEquiv.refl F (Mu0 F n), by simp⟩
/-- **Theorem 3.1** (`\label{0}`, `main.tex:305-318`): local automorphisms of $\mu_0$. -/
theorem mu0_isLocalAutomorphism_iff (Φ : Mu0 F n →ₗ[F] Mu0 F n) [IsAlgClosed F] [CharZero F] :
    IsLocalAutomorphism F (Mu0 F n) Φ ↔ IsMu0LocalAutMatrix (mu0Matrix Φ) := by
  constructor
  · intro hΦ; rw [isLocalAutomorphism_iff] at hΦ; rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨fun i ↦ Fin.elim0 i, fun k ↦ Fin.elim0 k⟩
    · have : NeZero n := ⟨by omega⟩; have hpt (j i : Fin n) : ∃ a : Fin n → F, a 0 ≠ 0 ∧
        mu0Matrix Φ i j = hPC a (j.1 + 1) i := by
        obtain ⟨ψ, hψ⟩ := hΦ (Mu0.e F n j); obtain ⟨a, ha0, _, hc⟩ := (mu0_automorphism_iff (toLE
          ψ).toLinearMap).mp ⟨ψ, rfl⟩; have h2 := hc j i; rw [LinearEquiv.coe_toLinearMap,
          nonUnitalAlgEquivToLinearEquiv_apply] at h2; exact ⟨a, ha0, (congrArg (fun u : Mu0 F n ↦
          u.coords i) hψ).trans h2⟩
      refine ⟨fun i j hij ↦ ?_, fun k ↦ ?_⟩
      · obtain ⟨a, _, h⟩ := hpt j i; exact h.trans (hPC_zero a (by omega))
      · obtain ⟨a, ha0, h⟩ := hpt k k; rw [h, hPC_diag]; exact pow_ne_zero (k.1 + 1) ha0
  · rintro ⟨hlow, hdiag⟩; exact mu0_localAut_of_diag_pow Φ hlow fun k ↦ algClosed_pow_ne_zero (hdiag
      k) (by omega)
/-- **Errata Counterexample to Theorem 3.1**: zero map on $\mu_0$ ($n \ge 1$). -/
theorem mu0_not_isLocalAutomorphism_zero [NeZero n] : (∀ i j : Fin n, i.1 < j.1 → mu0Matrix (0 : Mu0
    F n →ₗ[F] Mu0 F n) i j = 0) ∧ ¬ IsLocalAutomorphism F (Mu0 F n) (0 : Mu0 F n →ₗ[F] Mu0 F n) :=
    by
  refine ⟨fun _ _ _ ↦ rfl, fun h ↦ ?_⟩; rw [isLocalAutomorphism_iff] at h; obtain ⟨ψ, hψ⟩ := h
    (Mu0.e F n 0); have he0 : Mu0.e F n 0 = 0 := ψ.injective (hψ.symm.trans (map_zero ψ).symm);
    exact (one_ne_zero : (1 : F) ≠ 0)
    (by simpa [Mu0.e_coords] using congrArg (fun u : Mu0 F n ↦ u.coords 0) he0)
/-! ### 3. Shared Local Automorphism Machinery for Filiform Algebras ($n > 3$) -/
private lemma homPoly_upd_last (hn : 3 < n) [DecidableEq (Fin n)] (a : Fin n → R) (v : R) (m : ℕ)
    (hm : 1 ≤ m) {k : Fin n} (hk : k.1 + 1 < n) : hPC (upd a (iL hn) v) m k = hPC a m k :=
    homPolyCoeff_congr_lt fun s hs ↦ upd_ne (ne_val (by dsimp; omega)) _ _
private lemma filEnd_e_last_pos (hn : 3 < n) (a : Fin n → R) (b_n2 b_n1 b_n α γ : R) (h1 : a (i0 hn)
    * b_n2 + γ * a (iL hn) * b_n = 0) (h2 : α * a (i0 hn) * b_n = α * a (i0 hn) ^ (n - 1)) (h3 : γ *
    b_n ^ 2 = γ * a (i0 hn) ^ (n - 1)) {i : Fin n} (hi0 : 0 < i.1) (hin : i.1 + 1 < n) : (fEnd a
    b_n2 b_n1 b_n α γ (fE R n α γ i)).coords (iL hn) = 0 := by
  have hprod : fE R n α γ (i0 hn) * fE R n α γ ⟨i.1 - 1, by omega⟩ = fE R n α γ i :=
    (by rw [FiliformModel.e_mul_e_of_lt (by dsimp; omega)]; congr 1; ext; dsimp; omega); rw [←
    hprod, filiformEndOfParams_map_mul hn a b_n2 b_n1 b_n α γ h1 h2 h3]; exact
    FiliformModel.mul_coords_last _ _ (by dsimp; omega)
private lemma filEnd_e_lt (hn : 3 < n) (a : Fin n → R) (b_n2 b_n1 b_n α γ : R) (h1 : a (i0 hn) *
    b_n2 + γ * a (iL hn) * b_n = 0) (h2 : α * a (i0 hn) * b_n = α * a (i0 hn) ^ (n - 1)) (h3 : γ *
    b_n ^ 2 = γ * a (i0 hn) ^ (n - 1)) {i k : Fin n} (hi : i.1 + 1 < n) (hk : k.1 + 1 < n) : (fEnd a
    b_n2 b_n1 b_n α γ (fE R n α γ i)).coords k = hPC a (i.1 + 1) k + if i.1 = 1 ∧ k.1 + 2 = n then α
    * a (i0 hn) * a (iL hn) + γ * a (iL hn) * a (iL hn) else 0 := by
  obtain ⟨m, hm⟩ : ∃ m, i.1 = m := ⟨i.1, rfl⟩; induction m generalizing i k with
  | zero => rw [show i = i0 hn from Fin.ext hm, filiformEndOfParams_e_zero (by omega)]; simp
      [homPolyCoeff_one]
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; rw [show i = ⟨1, by omega⟩ from Fin.ext hm, filiformEndOfParams_e_one hn,
        FiliformModel.mul_coords]; dsimp; simp only [hk, ↓reduceIte, true_and]; congr 1
      · rw [homPolyCoeff_succ a le_rfl k]; simp only [homPolyCoeff_one]
      · split_ifs with h1' h2' <;> (first | rfl | omega)
    · have hprod : fE R n α γ (i0 hn) * fE R n α γ ⟨m, by omega⟩ = fE R n α γ i :=
        (by rw [FiliformModel.e_mul_e_of_lt (by dsimp; omega)]; congr 1; ext; dsimp; omega); have
        hzn := filEnd_e_last_pos hn a b_n2 b_n1 b_n α γ h1 h2 h3 (i := ⟨m, by omega⟩)
        (by dsimp; omega) (by dsimp; omega); rw [← hprod, filiformEndOfParams_map_mul hn a b_n2 b_n1
        b_n α γ h1 h2 h3, filiformEndOfParams_e_zero (by omega), FiliformModel.mul_coords]; simp
        only [hm, show m + 1 ≠ 1 by omega, false_and, ↓reduceIte, add_zero, hk]; rw
        [dite_eq_right_iff.mpr (fun _ ↦ by rw [hzn]; ring), add_zero, homPolyCoeff_succ a
        (by omega : 1 ≤ m + 1) k]; refine Finset.sum_congr rfl fun p hp ↦ ?_; rw [Finset.mem_filter]
        at hp; rw [ih (i := ⟨m, by omega⟩) (by dsimp; omega) (by omega) rfl, ite_r
        (fun h ↦ by omega), add_zero]
private lemma filEnd_e_last (hn : 3 < n) (a : Fin n → R) (b_n2 b_n1 b_n α γ : R) (k : Fin n) : (fEnd
    a b_n2 b_n1 b_n α γ (fE R n α γ (iL hn))).coords k = (if k.1 + 3 = n then b_n2 else 0) + (if k.1
    + 2 = n then b_n1 else 0) + (if k.1 + 1 = n then b_n else 0) := by
  rw [filiformEndOfParams_e_last hn]; simp only [fAdd_c, FiliformModel.smul_coords, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, FiliformModel.e_coords, Fin.ext_iff]; split_ifs <;>
    (first | (exfalso; omega) | ring)
private lemma filEnd_e_last_self (hn : 3 < n) (a : Fin n → R) (b_n2 b_n1 b_n α γ : R) :
    (fEnd a b_n2 b_n1 b_n α γ (fE R n α γ (iL hn))).coords (iL hn) = b_n := by
  rw [filEnd_e_last hn]; dsimp; split_ifs <;> (first | (exfalso; omega) | ring)
private lemma filEnd_coords_lt (hn : 3 < n) (a : Fin n → R) (b_n2 b_n1 b_n α γ : R) (h1 : a (i0 hn)
    * b_n2 + γ * a (iL hn) * b_n = 0) (h2 : α * a (i0 hn) * b_n = α * a (i0 hn) ^ (n - 1)) (h3 : γ *
    b_n ^ 2 = γ * a (i0 hn) ^ (n - 1)) (x : FMod R n α γ) {k : Fin n} (hk : k.1 + 1 < n) : (fEnd a
    b_n2 b_n1 b_n α γ x).coords k = (∑ i : Fin n, x.coords i * hPC a (i.1 + 1) k) + (if k.1 + 3 = n
    then x.coords (iL hn) * b_n2 else 0) + (if k.1 + 2 = n then x.coords ⟨1, by omega⟩ * (α * a (i0
    hn) * a (iL hn) + γ * a (iL hn) * a (iL hn)) + x.coords (iL hn) * b_n1 else 0) := by
  have : NeZero n := ⟨by omega⟩; let φ := fEnd a b_n2 b_n1 b_n α γ; let i_n : Fin n := (iL hn); let
    i_1 : Fin n := ⟨1, by omega⟩; rw [fMat_sum, ← Finset.sum_erase_add _ _ (Finset.mem_univ i_n), ←
    Finset.sum_erase_add (f := fun i : Fin n ↦ x.coords i * hPC a (i.1 + 1) k) _ (Finset.mem_univ
    i_n)]; have hlast_poly : x.coords i_n * hPC a (i_n.1 + 1) k = 0 :=
    (by rw [hPC_zero a (by dsimp [i_n]; omega), mul_zero]); rw [hlast_poly, add_zero, fMat_app,
    filEnd_e_last hn]; simp only [show ¬ (k.1 + 1 = n) by omega, ↓reduceIte, add_zero]; have h1_mem
    : i_1 ∈ (Finset.univ : Finset (Fin n)).erase i_n :=
    (by rw [Finset.mem_erase]; exact ⟨ne_val (by dsimp [i_1, i_n]; omega), Finset.mem_univ _⟩); have
    hsum_L := (Finset.sum_erase_add ((Finset.univ : Finset (Fin n)).erase i_n) (fun i : Fin n ↦ (φ
    (fE R n α γ i)).coords k * x.coords i) h1_mem).symm; have hsum_R := (Finset.sum_erase_add
    ((Finset.univ : Finset (Fin n)).erase i_n) (fun i : Fin n ↦ x.coords i * hPC a (i.1 + 1) k)
    h1_mem).symm; have h_other : (∑ i ∈ ((Finset.univ : Finset (Fin n)).erase i_n).erase i_1, (φ (fE
    R n α γ i)).coords k * x.coords i) = ∑ i ∈ ((Finset.univ : Finset (Fin n)).erase i_n).erase i_1,
    x.coords i * hPC a (i.1 + 1) k := (by
    refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_erase, Finset.mem_erase] at hi; have
      hi_lt : i.1 + 1 < n := (by have : i.1 ≠ n - 1 := fun h ↦ hi.2.1 (Fin.ext h); omega); have
      hi_ne1 : i.1 ≠ 1 := fun h ↦ hi.1 (Fin.ext h); rw [filEnd_e_lt hn a b_n2 b_n1 b_n α γ h1 h2 h3
      hi_lt hk, ite_r (fun h ↦ (hi_ne1 h.1).elim), add_zero, mul_comm])
  change (∑ i ∈ (Finset.univ : Finset (Fin n)).erase i_n, (φ (fE R n α γ i)).coords k * x.coords i)
    + _ = _; rw [hsum_L, hsum_R, h_other, filEnd_e_lt hn a b_n2 b_n1 b_n α γ h1 h2 h3 (i := i_1)
    (by dsimp [i_1]; omega) hk]; dsimp [i_1, i_n]; split_ifs <;> (first | (exfalso; omega) | ring)
private lemma filEnd_coords_last (hn : 3 < n) (a : Fin n → R) (b_n2 b_n1 b_n α γ : R) (h1 : a (i0
    hn) * b_n2 + γ * a (iL hn) * b_n = 0) (h2 : α * a (i0 hn) * b_n = α * a (i0 hn) ^ (n - 1)) (h3 :
    γ * b_n ^ 2 = γ * a (i0 hn) ^ (n - 1)) (x : FMod R n α γ) : (fEnd a b_n2 b_n1 b_n α γ x).coords
    (iL hn) = x.coords (i0 hn) * a (iL hn) + x.coords (iL hn) * b_n := by
  let φ := fEnd a b_n2 b_n1 b_n α γ; let i_n : Fin n := (iL hn); let i_0 : Fin n := (i0 hn); rw
    [fMat_sum, ← Finset.sum_erase_add _ _ (Finset.mem_univ i_n)]; have h0_mem : i_0 ∈ (Finset.univ :
    Finset (Fin n)).erase i_n :=
    (by rw [Finset.mem_erase]; exact ⟨ne_val (by dsimp [i_0, i_n]; omega), Finset.mem_univ _⟩); have
    hsum_L := (Finset.sum_erase_add ((Finset.univ : Finset (Fin n)).erase i_n) (fun i : Fin n ↦ (φ
    (fE R n α γ i)).coords i_n * x.coords i) h0_mem).symm; have h_mid : (∑ i ∈ ((Finset.univ :
    Finset (Fin n)).erase i_n).erase i_0, (φ (fE R n α γ i)).coords i_n * x.coords i) = 0 := (by
    refine Finset.sum_eq_zero fun i hi ↦ ?_; rw [Finset.mem_erase, Finset.mem_erase] at hi; have hi0
      : 0 < i.1 := (by have : i.1 ≠ 0 := fun h ↦ hi.1 (Fin.ext h); omega); have hin : i.1 + 1 < n :=
      (by have : i.1 ≠ n - 1 := fun h ↦ hi.2.1 (Fin.ext h); omega); rw [filEnd_e_last_pos hn a b_n2
      b_n1 b_n α γ h1 h2 h3 hi0 hin, zero_mul])
  change (∑ i ∈ (Finset.univ : Finset (Fin n)).erase i_n, (φ (fE R n α γ i)).coords i_n * x.coords
    i) + (φ (fE R n α γ i_n)).coords i_n * x.coords i_n = _; rw [hsum_L, h_mid, zero_add,
    filiformEndOfParams_e_zero (by omega), filEnd_e_last_self hn]; ring
private lemma filLocal_params (hn : 3 < n) {Φ : FMod F n α γ →ₗ[F] FMod F n α γ} (hΦ :
    IsLocalAutomorphism F (FMod F n α γ) Φ) (x : FMod F n α γ) : ∃ (a : Fin n → F) (b_n2 b_n1 b_n :
    F), Φ x = fEnd a b_n2 b_n1 b_n α γ x ∧ a (i0 hn) ≠ 0 ∧ b_n ≠ 0 ∧ a (i0 hn) * b_n2 + γ * a (iL
    hn) * b_n = 0 ∧ α * a (i0 hn) * b_n = α * a (i0 hn) ^ (n - 1) ∧ γ * b_n ^ 2 = γ * a (i0 hn) ^ (n
    - 1) := by
  rw [isLocalAutomorphism_iff] at hΦ; obtain ⟨ψ, hψ⟩ := hΦ x; obtain ⟨a, b_n2, b_n1, b_n, hφ, ha0,
    hbn, h1, h2, h3⟩ := (filiformModel_automorphism_iff hn (toLE ψ).toLinearMap).mp ⟨ψ, rfl⟩; refine
    ⟨a, b_n2, b_n1, b_n, ?_, ha0, hbn, h1, h2, h3⟩; rw [hψ, ← nonUnitalAlgEquivToLinearEquiv_apply,
    ← LinearEquiv.coe_toLinearMap, hφ]
private lemma filLocal_up (hn : 3 < n) {Φ : FMod F n α γ →ₗ[F] FMod F n α γ} (hΦ :
    IsLocalAutomorphism F (FMod F n α γ) Φ) {i j : Fin n} (hij : i.1 < j.1) (hj : j.1 + 1 < n) :
    fMat Φ i j = 0 := by
  have : NeZero n := ⟨by omega⟩; obtain ⟨a, b_n2, b_n1, b_n, heq, _, _, h1, h2, h3⟩ :=
    filLocal_params hn hΦ (fE F n α γ j); rw [fMat_app, heq, filEnd_e_lt hn a b_n2 b_n1 b_n α γ h1
    h2 h3 hj (by omega), hPC_zero a (by omega), ite_r (fun h ↦ by omega), add_zero]
private lemma filLocal_col (hn : 3 < n) {Φ : FMod F n α γ →ₗ[F] FMod F n α γ} (hΦ :
    IsLocalAutomorphism F (FMod F n α γ) Φ) {i : Fin n} (hi : i.1 + 3 < n) : fMat Φ i (iL hn) = 0 :=
  by obtain ⟨a, b_n2, b_n1, b_n, heq, _, _, _, _, _⟩ := filLocal_params hn hΦ (fE F n α γ (iL hn))
     rw [fMat_app, heq, filEnd_e_last hn]; split_ifs <;> (first | (exfalso; omega) | ring)
private lemma filLocal_col_g0 (hn : 3 < n) {Φ : FMod F n α 0 →ₗ[F] FMod F n α 0} (hΦ :
    IsLocalAutomorphism F (FMod F n α 0) Φ) {i : Fin n} (hi : i.1 < n - 1) (hi2 : i.1 + 2 ≠ n) :
    fMat Φ i (iL hn) = 0 := by
  obtain ⟨a, b_n2, b_n1, b_n, heq, ha0, _, h1, _, _⟩ := filLocal_params hn hΦ (fE F n α 0 (iL hn))
  have hb2 : b_n2 = 0 := mul_left_cancel₀ ha0 (by linear_combination h1); subst hb2
  rw [fMat_app, heq, filEnd_e_last hn]; split_ifs <;> (first | (exfalso; omega) | ring)
private lemma filLocal_row (hn : 3 < n) {Φ : FMod F n α γ →ₗ[F] FMod F n α γ} (hΦ :
    IsLocalAutomorphism F (FMod F n α γ) Φ) {j : Fin n} (hj0 : 0 < j.1) (hjn : j.1 + 1 < n) : fMat Φ
    (iL hn) j = 0 := by
  obtain ⟨a, b_n2, b_n1, b_n, heq, _, _, h1, h2, h3⟩ := filLocal_params hn hΦ (fE F n α γ j); rw
    [fMat_app, heq, filEnd_e_last_pos hn a b_n2 b_n1 b_n α γ h1 h2 h3 hj0 hjn]
private lemma filLocal_diag (hn : 3 < n) {Φ : FMod F n α γ →ₗ[F] FMod F n α γ} (hΦ :
    IsLocalAutomorphism F (FMod F n α γ) Φ) (k : Fin n) : fMat Φ k k ≠ 0 := by
  have : NeZero n := ⟨by omega⟩; obtain ⟨a, b_n2, b_n1, b_n, heq, ha0, hbn, h1, h2, h3⟩ :=
    filLocal_params hn hΦ (fE F n α γ k); rw [fMat_app, heq]; by_cases hk : k.1 + 1 < n
  · rw [filEnd_e_lt hn a b_n2 b_n1 b_n α γ h1 h2 h3 hk hk, ite_r (fun h ↦ by omega), add_zero,
      hPC_diag]; exact pow_ne_zero (k.1 + 1) ha0
  · rw [show k = (iL hn) from Fin.ext (by dsimp; omega), filEnd_e_last_self hn]; exact hbn
private lemma filLocal_pair (hn : 3 < n) {Φ : FMod F n α γ →ₗ[F] FMod F n α γ} (hΦ :
    IsLocalAutomorphism F (FMod F n α γ) Φ) {m : Fin n} (hm0 : 0 < m.1) (hmn : m.1 + 3 < n ∨ (γ = 0
    ∧ m.1 + 2 < n)) : ∃ a₀ b_n : F, a₀ ≠ 0 ∧ b_n ≠ 0 ∧ a₀ ^ (m.1 + 1) = fMat Φ m m ∧ b_n = fMat Φ
    (iL hn) (iL hn) ∧ α * a₀ * b_n = α * a₀ ^ (n - 1) ∧ γ * b_n ^ 2 = γ * a₀ ^ (n - 1) := by
  have : NeZero n := ⟨by omega⟩; have hm2 : m.1 + 2 < n := (by rcases hmn with h | ⟨_, h⟩ <;> omega)
  let e_m := fE F n α γ m; let e_n := fE F n α γ (iL hn); obtain ⟨a, b_n2, b_n1, b_n, heq, ha0, hbn,
    h1, h2, h3⟩ := filLocal_params hn hΦ (e_m + e_n); have hcol_m : fMat Φ m (iL hn) = 0 := (by
    rcases hmn with h | ⟨rfl, h⟩ <;> [exact filLocal_col hn hΦ h; exact filLocal_col_g0 hn hΦ
      (by omega) (by omega)]); have hrow_m : fMat Φ (iL hn) m = 0 := filLocal_row hn hΦ hm0
    (by omega); refine ⟨a (i0 hn), b_n, ha0, hbn, ?_, ?_, h2, h3⟩
  · have hm_eq := congrArg (fun u : FMod F n α γ ↦ u.coords m) heq; rw [map_add, fAdd_c,
      Pi.add_apply, ← fMat_app, ← fMat_app, hcol_m, add_zero, map_add, fAdd_c, Pi.add_apply,
      filEnd_e_lt hn a b_n2 b_n1 b_n α γ h1 h2 h3 (by omega) (by omega), ite_r (fun h ↦ by omega),
      add_zero, hPC_diag, filEnd_e_last hn] at hm_eq; have h_last_m : (if m.1 + 3 = n then b_n2 else
      0) + (if m.1 + 2 = n then b_n1 else 0) + (if m.1 + 1 = n then b_n else 0) = 0 := (by
      rcases hmn with h | ⟨rfl, h⟩
      · split_ifs <;> (first | (exfalso; omega) | ring)
      · have hb2 : b_n2 = 0 := mul_left_cancel₀ ha0 (by linear_combination h1); subst hb2
        split_ifs <;> (first | (exfalso; omega) | ring))
    rw [h_last_m, add_zero] at hm_eq; exact hm_eq.symm
  · have hn_eq := congrArg (fun u : FMod F n α γ ↦ u.coords (iL hn)) heq; rw [map_add, fAdd_c,
      Pi.add_apply, ← fMat_app, ← fMat_app, hrow_m, zero_add, map_add, fAdd_c, Pi.add_apply,
      filEnd_e_last_pos hn a b_n2 b_n1 b_n α γ h1 h2 h3 hm0 (by omega), zero_add,
      filEnd_e_last_self hn] at hn_eq; exact hn_eq.symm
private lemma filMat_coords_lt (hn : 3 < n) (Φ : FMod F n α γ →ₗ[F] FMod F n α γ) (hup : IsFilUp Φ)
    (x : FMod F n α γ) {m₀ : Fin n} (hm₀ : m₀.1 + 1 < n) (hx_lt : ∀ s : Fin n, s.1 < m₀.1 → x.coords
    s = 0) : (∀ i : Fin n, i.1 < m₀.1 → (Φ x).coords i = fMat Φ i (iL hn) * x.coords (iL hn)) ∧ (Φ
    x).coords m₀ = fMat Φ m₀ m₀ * x.coords m₀ + fMat Φ m₀ (iL hn) * x.coords (iL hn) := by
  let i_n : Fin n := (iL hn); refine ⟨fun i hi ↦ ?_, ?_⟩
  · rw [fMat_sum, ← Finset.sum_erase_add _ _ (Finset.mem_univ i_n)]; suffices h0 : ∑ j ∈
      (Finset.univ : Finset (Fin n)).erase i_n, fMat Φ i j * x.coords j = 0 from
      (by rw [h0, zero_add]); refine Finset.sum_eq_zero fun j hj ↦ ?_; rw [Finset.mem_erase] at hj
    have hj_lt : j.1 + 1 < n := (by have : j.1 ≠ n - 1 := fun h ↦ hj.1 (Fin.ext h); omega); by_cases
      hjm : j.1 < m₀.1 <;> [rw [hx_lt j hjm, mul_zero]; rw [hup i j (by omega) hj_lt, zero_mul]]
  · rw [fMat_sum, ← Finset.sum_erase_add _ _ (Finset.mem_univ i_n)]; congr 1; have hm_mem : m₀ ∈
      (Finset.univ : Finset (Fin n)).erase i_n :=
      (by rw [Finset.mem_erase]; exact ⟨ne_val (by dsimp [i_n]; omega), Finset.mem_univ _⟩); rw [←
      Finset.sum_erase_add _ _ hm_mem]; suffices h0 : ∑ j ∈ ((Finset.univ : Finset (Fin n)).erase
      i_n).erase m₀, fMat Φ m₀ j * x.coords j = 0 from (by rw [h0, zero_add]); refine
      Finset.sum_eq_zero fun j hj ↦ ?_; rw [Finset.mem_erase, Finset.mem_erase] at hj; have hj_lt :
      j.1 + 1 < n := (by have : j.1 ≠ n - 1 := fun h ↦ hj.2.1 (Fin.ext h); omega); rcases
      Nat.lt_trichotomy j.1 m₀.1 with hlt | heq | hgt <;> [rw [hx_lt j hlt, mul_zero]; exact (hj.1
      (Fin.ext heq)).elim; rw [hup m₀ j hgt hj_lt, zero_mul]]
private lemma filMat_coords_last (hn : 3 < n) (Φ : FMod F n α γ →ₗ[F] FMod F n α γ) (hrow : IsFilRow
    hn Φ) (x : FMod F n α γ) (hx0 : x.coords (i0 hn) = 0) : (Φ x).coords (iL hn) = fMat Φ (iL hn)
    (iL hn) * x.coords (iL hn) := by
  let i_n : Fin n := (iL hn); rw [fMat_sum, Finset.sum_eq_single i_n (fun j _ hne ↦ ?_) (fun h ↦ (h
    (Finset.mem_univ _)).elim)]; by_cases hj0 : j.1 = 0 <;> [rw [show j = (i0 hn) from Fin.ext hj0,
    hx0, mul_zero]; rw [hrow j (by omega)
    (by have : j.1 ≠ n - 1 := fun h ↦ hne (Fin.ext h); omega), zero_mul]]
private lemma fil_aut_x0_ne (hn : 3 < n) [CharZero F] (Φ : FMod F n α γ →ₗ[F] FMod F n α γ) (hup :
    IsFilUp Φ) (hcol : IsFilCol3 hn Φ) (ha0 : fMat Φ (i0 hn) (i0 hn) ≠ 0) (x : FMod F n α γ) (hx0 :
    x.coords (i0 hn) ≠ 0) (b_n : F) (hbn : b_n ≠ 0) (h2 : α * fMat Φ (i0 hn) (i0 hn) * b_n = α *
    fMat Φ (i0 hn) (i0 hn) ^ (n - 1)) (h3 : γ * b_n ^ 2 = γ * fMat Φ (i0 hn) (i0 hn) ^ (n - 1)) : ∃
    ψ : FMod F n α γ ≃ₙₐ[F] FMod F n α γ, Φ x = ψ x := by
  have : NeZero n := ⟨by omega⟩; let i_0 : Fin n := (i0 hn); let i_n : Fin n := (iL hn); let a₀ : F
    := fMat Φ i_0 i_0; let a_n1 : F := (x.coords i_0)⁻¹ * ((Φ x).coords i_n - x.coords i_n * b_n);
    let b_n2 : F := -γ * a_n1 * b_n * a₀⁻¹; let T : Fin n → F := fun k ↦ (Φ x).coords k - (if k.1 +
    3 = n then x.coords i_n * b_n2 else 0) - (if k.1 + 2 = n then x.coords ⟨1, by omega⟩ * (α * a₀ *
    a_n1 + γ * a_n1 * a_n1) else 0); have hT0 : T i_0 = x.coords i_0 * a₀ ^ (i_0.1 + 1) := (by
    have h0 := (filMat_coords_lt hn Φ hup x (m₀ := i_0) (by dsimp [i_0]; omega)
      (fun s hs ↦ by dsimp [i_0] at hs; omega)).2; rw [hcol i_0 (by dsimp [i_0]; omega), zero_mul,
      add_zero] at h0; change (Φ x).coords i_0 - _ - _ = _; rw [ite_r
      (fun h ↦ by dsimp [i_0] at h; omega), ite_r (fun h ↦ by dsimp [i_0] at h; omega), sub_zero,
      sub_zero, h0]; dsimp [i_0, a₀]; ring); obtain ⟨a, ha0_eq, hatail, hsol⟩ :=
    exists_homPolyCoeff_solution x.coords (m₀ := i_0) (fun s hs ↦ by dsimp [i_0] at hs; omega) hx0
    ha0 (fun _ ↦ a_n1) T hT0 (n - 2) (by dsimp [i_0]; omega); have ha0' : a i_0 = a₀ := ha0_eq; have
    han1' : a i_n = a_n1 := hatail i_n (by dsimp [i_n]; omega); have h1' : a i_0 * b_n2 + γ * a i_n
    * b_n = 0 := (by
    rw [ha0', han1']; dsimp [b_n2]; have : a₀ * a₀⁻¹ = 1 := mul_inv_cancel₀ ha0; linear_combination
      -γ * a_n1 * b_n * this); have h2' : α * a i_0 * b_n = α * a i_0 ^ (n - 1) := (by rwa [ha0'])
  have h3' : γ * b_n ^ 2 = γ * a i_0 ^ (n - 1) := (by rwa [ha0']); refine ⟨fAut hn a b_n2 0 b_n α γ
    (by rwa [ha0']) hbn h1' h2' h3', ?_⟩; ext k; rw [filiformAutomorphismOfParams_apply]; by_cases
    hk : k.1 + 1 < n
  · rw [filEnd_coords_lt hn a b_n2 0 b_n α γ h1' h2' h3' x hk, hsol k (Nat.zero_le _)
      (by dsimp [i_0]; omega), ha0', han1']; dsimp [T, i_n]; split_ifs <;> ring
  · rw [show k = i_n from Fin.ext (by dsimp [i_n]; omega), filEnd_coords_last hn a b_n2 0 b_n α γ
      h1' h2' h3' x, han1']; change _ = x.coords i_0 * a_n1 + x.coords i_n * b_n; dsimp [a_n1]; rw
      [mul_inv_cancel_left₀ hx0, sub_add_cancel]
private lemma fil_poly_prefix (hn : 3 < n) [CharZero F] (Φ : FMod F n α γ →ₗ[F] FMod F n α γ) (hup :
    IsFilUp Φ) {x : FMod F n α γ} (M : ℕ) (hM : M ≤ n - 1) (hcolM : ∀ i : Fin n, i.1 < M → fMat Φ i
    (iL hn) * x.coords (iL hn) = 0) (hx0 : x.coords (i0 hn) = 0) (P : F → Prop) (hP_ne : ∀ a₀, P a₀
    → a₀ ≠ 0) (hP_default : ∃ a₀ : F, P a₀) (hP_compat : ∀ m : Fin n, 0 < m.1 → m.1 < M → ∃ a₀ : F,
    P a₀ ∧ a₀ ^ (m.1 + 1) = fMat Φ m m) : ∃ (a : Fin n → F) (a₀ : F), P a₀ ∧ a (i0 hn) = a₀ ∧ a
    (iL hn) = 0 ∧ ∀ k : Fin n, k.1 < M → ∑ j : Fin n, x.coords j * hPC a (j.1 + 1) k = (Φ x).coords
    k := by
  have : NeZero n := ⟨by omega⟩; by_cases hne : ∃ j : Fin n, j.1 < M ∧ x.coords j ≠ 0
  · obtain ⟨m₀, hm₀_lt, hxm₀, hx_lt⟩ := exists_first_nonzero hne; have hm₀_pos : 0 < m₀.1 := (by
      have : m₀.1 ≠ 0 := fun h ↦ hxm₀ (by rw [show m₀ = (i0 hn) from Fin.ext h, hx0]); omega)
    obtain ⟨a₀, hPa₀, ha₀_pow⟩ := hP_compat m₀ hm₀_pos hm₀_lt; obtain ⟨hΦ_lt, hΦ_m₀⟩ :=
      filMat_coords_lt hn Φ hup x (by omega) hx_lt; have hTm₀ : (Φ x).coords m₀ = x.coords m₀ * a₀ ^
      (m₀.1 + 1) := (by rw [hΦ_m₀, hcolM m₀ hm₀_lt, add_zero, ← ha₀_pow, mul_comm]); obtain ⟨a,
      ha0_eq, hatail, hsol⟩ := exists_homPolyCoeff_solution x.coords hx_lt hxm₀ (hP_ne a₀ hPa₀) 0 (Φ
      x).coords hTm₀ (M - 1 - m₀.1) (by omega); refine ⟨a, a₀, hPa₀, ha0_eq, hatail (iL hn)
      (by dsimp; omega), fun k hk ↦ ?_⟩; by_cases hkm : k.1 < m₀.1
    · rw [hΦ_lt k hkm, hcolM k hk]; refine Finset.sum_eq_zero fun j _ ↦ ?_; by_cases hj : j.1 < m₀.1
        <;> [rw [hx_lt j hj, zero_mul]; rw [hPC_zero a (by omega), mul_zero]]
    · exact hsol k (by omega) (by omega)
  · obtain ⟨a₀, hPa₀⟩ := hP_default; let a : Fin n → F := upd 0 (i0 hn) a₀; refine ⟨a, a₀, hPa₀,
      Function.update_self _ _ _, upd_ne (ne_val (by dsimp; omega)) _ _, fun k hk ↦ ?_⟩; have hx_lt
      : ∀ s : Fin n, s.1 < k.1 → x.coords s = 0 := fun s hs ↦
      (by by_contra hxs; exact hne ⟨s, by omega, hxs⟩); have hxk : x.coords k = 0 :=
      (by by_contra hxk; exact hne ⟨k, hk, hxk⟩); obtain ⟨_, hΦ_k⟩ := filMat_coords_lt hn Φ hup x
      (m₀ := k) (by omega) hx_lt; rw [hΦ_k, hxk, mul_zero, zero_add, hcolM k hk]; refine
      Finset.sum_eq_zero fun j _ ↦ ?_; by_cases hj : j.1 ≤ k.1 <;>
      [rw [show x.coords j = 0 by by_contra hxj; exact hne ⟨j, by omega, hxj⟩, zero_mul];
        rw [hPC_zero a (by omega), mul_zero]]
private lemma fil_aut_xn_eq0 (hn : 3 < n) [CharZero F] (Φ : FMod F n α γ →ₗ[F] FMod F n α γ) (hup :
    IsFilUp Φ) (hrow : IsFilRow hn Φ) (x : FMod F n α γ) (hx0 : x.coords (i0 hn) = 0) (hcol_x : ∀ i
    : Fin n, i.1 + 1 < n → fMat Φ i (iL hn) * x.coords (iL hn) = 0) (hpow : ∀ m : Fin n, 0 < m.1 →
    m.1 + 1 < n → ∃ a₀ b_n : F, a₀ ≠ 0 ∧ b_n ≠ 0 ∧ a₀ ^ (m.1 + 1) = fMat Φ m m ∧ α * a₀ * b_n = α *
    a₀ ^ (n - 1) ∧ γ * b_n ^ 2 = γ * a₀ ^ (n - 1) ∧ x.coords (iL hn) * b_n = fMat Φ (iL hn) (iL hn)
    * x.coords (iL hn)) : ∃ ψ : FMod F n α γ ≃ₙₐ[F] FMod F n α γ, Φ x = ψ x := by
  let P : F → Prop := fun a₀ ↦ a₀ ≠ 0 ∧ ∃ b_n : F, b_n ≠ 0 ∧ α * a₀ * b_n = α * a₀ ^ (n - 1) ∧ γ *
    b_n ^ 2 = γ * a₀ ^ (n - 1) ∧ x.coords (iL hn) * b_n = fMat Φ (iL hn) (iL hn) * x.coords (iL hn);
    have hP_def : ∃ a₀ : F, P a₀ := (by
    obtain ⟨a₀, b_n, ha₀, hbn, _, h2, h3, hlast⟩ := hpow ⟨1, by omega⟩ (by dsimp; omega)
      (by dsimp; omega); exact ⟨a₀, ha₀, b_n, hbn, h2, h3, hlast⟩); obtain ⟨a, a₀, ⟨ha₀, b_n, hbn,
    h2, h3, hlast⟩, ha0_eq, han1_eq, hsol⟩ := fil_poly_prefix hn Φ hup (n - 1) le_rfl
    (fun i hi ↦ hcol_x i (by omega)) hx0 P (fun _ h ↦ h.1) hP_def (fun m hm0 hmn ↦ by
      obtain ⟨a₀, b_n, ha₀, hbn, hpow_m, h2, h3, hlast⟩ := hpow m hm0 (by omega); exact ⟨a₀, ⟨ha₀,
        b_n, hbn, h2, h3, hlast⟩, hpow_m⟩); have h1' : a (i0 hn) * 0 + γ * a (iL hn) * b_n = 0 :=
    (by rw [han1_eq]; ring); have h2' : α * a (i0 hn) * b_n = α * a (i0 hn) ^ (n - 1) :=
    (by rwa [ha0_eq]); have h3' : γ * b_n ^ 2 = γ * a (i0 hn) ^ (n - 1) := (by rwa [ha0_eq]); refine
    ⟨fAut hn a 0 0 b_n α γ (by rwa [ha0_eq]) hbn h1' h2' h3', ?_⟩; ext k; rw
    [filiformAutomorphismOfParams_apply]; by_cases hk : k.1 + 1 < n
  · rw [filEnd_coords_lt hn a 0 0 b_n α γ h1' h2' h3' x hk, hsol k (by omega), han1_eq]; split_ifs
      <;> ring
  · rw [show k = (iL hn) from Fin.ext (by dsimp; omega), filEnd_coords_last hn a 0 0 b_n α γ h1' h2'
      h3' x, filMat_coords_last hn Φ hrow x hx0, hx0, zero_mul, zero_add, hlast]
private lemma fil_aut_g0_xn_ne (hn : 3 < n) [CharZero F] (Φ : FMod F n α 0 →ₗ[F] FMod F n α 0) (hup
    : IsFilUp Φ) (hcol : ∀ i : Fin n, i.1 + 2 < n → fMat Φ i (iL hn) = 0) (hrow : IsFilRow hn Φ)
    (hbn : fMat Φ (iL hn) (iL hn) ≠ 0) (x : FMod F n α 0) (hx0 : x.coords (i0 hn) = 0) (hxn :
    x.coords (iL hn) ≠ 0) (h_def : ∃ a₀ : F, a₀ ≠ 0 ∧ α * a₀ * fMat Φ (iL hn) (iL hn) = α * a₀ ^ (n
    - 1)) (h_compat : ∀ m : Fin n, 0 < m.1 → m.1 + 2 < n → ∃ a₀ : F, a₀ ≠ 0 ∧ a₀ ^ (m.1 + 1) = fMat
    Φ m m ∧ α * a₀ * fMat Φ (iL hn) (iL hn) = α * a₀ ^ (n - 1)) : ∃ ψ : FMod F n α 0 ≃ₙₐ[F] FMod F n
    α 0, Φ x = ψ x := by
  let i_n : Fin n := (iL hn); let i_n2 : Fin n := ⟨n - 2, by omega⟩; let b_n : F := fMat Φ i_n i_n;
    let P : F → Prop := fun a₀ ↦ a₀ ≠ 0 ∧ α * a₀ * b_n = α * a₀ ^ (n - 1); obtain ⟨a, a₀, ⟨ha₀, h2⟩,
    ha0_eq, han1_eq, hsol⟩ := fil_poly_prefix hn Φ hup (n - 2) (by omega)
    (fun i hi ↦ by rw [hcol i (by omega), zero_mul]) hx0 P (fun _ h ↦ h.1) h_def (fun m hm0 hmn ↦ by
      obtain ⟨a₀, ha₀, hpow_m, h2⟩ := h_compat m hm0 (by omega); exact ⟨a₀, ⟨ha₀, h2⟩, hpow_m⟩); let
    b_n1 : F := (x.coords i_n)⁻¹ * ((Φ x).coords i_n2 - ∑ j : Fin n, x.coords j * hPC a (j.1 + 1)
    i_n2); have h1' : a (i0 hn) * 0 + 0 * a i_n * b_n = 0 := (by ring); have h2' : α * a (i0 hn) *
    b_n = α * a (i0 hn) ^ (n - 1) := (by rwa [ha0_eq]); have h3' : (0 : F) * b_n ^ 2 = 0 * a (i0 hn)
    ^ (n - 1) := (by ring); refine ⟨fAut hn a 0 b_n1 b_n α 0 (by rwa [ha0_eq]) hbn h1' h2' h3', ?_⟩;
    ext k; rw [filiformAutomorphismOfParams_apply]; by_cases hk : k.1 + 1 < n
  · rw [filEnd_coords_lt hn a 0 b_n1 b_n α 0 h1' h2' h3' x hk, han1_eq]; by_cases hk2 : k.1 + 2 < n
    · rw [hsol k (by omega)]; split_ifs <;> (first | (exfalso; omega) | ring)
    · have hkeq : k = i_n2 := Fin.ext (by dsimp [i_n2]; omega); subst hkeq; dsimp [i_n2, i_n, b_n1];
        simp only [show ¬ (n - 2 + 3 = n) by omega, show n - 2 + 2 = n by omega, ↓reduceIte,
        mul_zero, add_zero]; rw [mul_inv_cancel_left₀ hxn]; ring
  · rw [show k = i_n from Fin.ext (by dsimp [i_n]; omega), filEnd_coords_last hn a 0 b_n1 b_n α 0
      h1' h2' h3' x, filMat_coords_last hn Φ hrow x hx0, hx0]; dsimp [b_n, i_n]; ring
private lemma fil_aut_g1_xn_ne (hn : 3 < n) [CharZero F] (Φ : FMod F n α 1 →ₗ[F] FMod F n α 1) (hup
    : IsFilUp Φ) (hcol : IsFilCol3 hn Φ) (hrow : IsFilRow hn Φ) (hbn : fMat Φ (iL hn) (iL hn) ≠ 0)
    (x : FMod F n α 1) (hx0 : x.coords (i0 hn) = 0) (hxn : x.coords (iL hn) ≠ 0) (h_def : ∃ a₀ : F,
    a₀ ≠ 0 ∧ α * a₀ * fMat Φ (iL hn) (iL hn) = α * a₀ ^ (n - 1) ∧ fMat Φ (iL hn) (iL hn) ^ 2 = a₀ ^
    (n - 1)) (h_compat : ∀ m : Fin n, 0 < m.1 → m.1 + 3 < n → ∃ a₀ : F, a₀ ≠ 0 ∧ a₀ ^ (m.1 + 1) =
    fMat Φ m m ∧ α * a₀ * fMat Φ (iL hn) (iL hn) = α * a₀ ^ (n - 1) ∧ fMat Φ (iL hn) (iL hn) ^ 2 =
    a₀ ^ (n - 1)) : ∃ ψ : FMod F n α 1 ≃ₙₐ[F] FMod F n α 1, Φ x = ψ x := by
  let i_0 : Fin n := (i0 hn); let i_n : Fin n := (iL hn); let i_n2 : Fin n := ⟨n - 2, by omega⟩; let
    i_n3 : Fin n := ⟨n - 3, by omega⟩; let b_n : F := fMat Φ i_n i_n; let P : F → Prop := fun a₀ ↦
    a₀ ≠ 0 ∧ α * a₀ * b_n = α * a₀ ^ (n - 1) ∧ b_n ^ 2 = a₀ ^ (n - 1); obtain ⟨a, a₀, ⟨ha₀, h2, h3⟩,
    ha0_eq, _, hsol⟩ := fil_poly_prefix hn Φ hup (n - 3) (by omega)
    (fun i hi ↦ by rw [hcol i (by omega), zero_mul]) hx0 P (fun _ h ↦ h.1) h_def (fun m hm0 hmn ↦ by
      obtain ⟨a₀, ha₀, hpow_m, h2, h3⟩ := h_compat m hm0 (by omega); exact ⟨a₀, ⟨ha₀, h2, h3⟩,
        hpow_m⟩); let b_n2 : F := (x.coords i_n)⁻¹ * ((Φ x).coords i_n3 - ∑ j : Fin n, x.coords j *
    hPC a (j.1 + 1) i_n3); let a_n1 : F := -a₀ * b_n2 * b_n⁻¹; let a' : Fin n → F := upd a i_n a_n1;
    have ha'0 : a' i_0 = a₀ := (by dsimp [a']; rw [upd_ne (ne_val (by dsimp [i_0, i_n]; omega)),
    ha0_eq]); have ha'n : a' i_n = a_n1 := Function.update_self _ _ _; have hpoly_eq {k : Fin n}
    (hk : k.1 + 1 < n) : (∑ j : Fin n, x.coords j * hPC a' (j.1 + 1) k) = ∑ j : Fin n, x.coords j *
    hPC a (j.1 + 1) k := Finset.sum_congr rfl fun j _ ↦
    (by rw [homPoly_upd_last hn a a_n1 (j.1 + 1) (Nat.le_add_left 1 j.1) hk]); let b_n1 : F :=
    (x.coords i_n)⁻¹ * ((Φ x).coords i_n2 - (∑ j : Fin n, x.coords j * hPC a' (j.1 + 1) i_n2) -
    x.coords ⟨1, by omega⟩ * (α * a₀ * a_n1 + 1 * a_n1 * a_n1)); have h1' : a' i_0 * b_n2 + 1 * a'
    i_n * b_n = 0 := (by
    rw [ha'0, ha'n]; dsimp [a_n1]; have : b_n⁻¹ * b_n = 1 := inv_mul_cancel₀ hbn; linear_combination
      -a₀ * b_n2 * this); have h2' : α * a' i_0 * b_n = α * a' i_0 ^ (n - 1) := (by rwa [ha'0]);
    have h3' : (1 : F) * b_n ^ 2 = 1 * a' i_0 ^ (n - 1) := (by rw [ha'0, one_mul, one_mul, h3]);
    refine ⟨fAut hn a' b_n2 b_n1 b_n α 1 (by rwa [ha'0]) hbn h1' h2' h3', ?_⟩; ext k; rw
    [filiformAutomorphismOfParams_apply]; by_cases hk : k.1 + 1 < n
  · rw [filEnd_coords_lt hn a' b_n2 b_n1 b_n α 1 h1' h2' h3' x hk, ha'0, ha'n]; by_cases hk3 : k.1 +
      3 < n
    · rw [hpoly_eq hk, hsol k (by omega)]; split_ifs <;> (first | (exfalso; omega) | ring)
    · by_cases hk2 : k.1 + 3 = n
      · rw [show k = i_n3 from Fin.ext (by dsimp [i_n3]; omega), hpoly_eq (by dsimp [i_n3]; omega)]
        dsimp [i_n3, i_n, b_n2]; simp only [show n - 3 + 3 = n by omega, show ¬ (n - 3 + 2 = n) by
          omega, ↓reduceIte, add_zero]; rw [mul_inv_cancel_left₀ hxn]; ring
      · rw [show k = i_n2 from Fin.ext (by dsimp [i_n2]; omega)]; dsimp [i_n2, i_n, b_n1]; simp only
          [show ¬ (n - 2 + 3 = n) by omega, show n - 2 + 2 = n by omega, ↓reduceIte, add_zero]; rw
          [mul_inv_cancel_left₀ hxn]; ring
  · rw [show k = i_n from Fin.ext (by dsimp [i_n]; omega), filEnd_coords_last hn a' b_n2 b_n1 b_n α
      1 h1' h2' h3' x, filMat_coords_last hn Φ hrow x hx0, hx0]; dsimp [b_n, i_n]; ring
/-! ### 4. Theorems 3.2–3.5: Local Automorphisms of $\mu_{1,1}, \mu_{1,2}, \mu_{1,3}, \mu_{1,4}$ -/
/-- Matrix characterization for local automorphisms of $\mu_{1,1}$ (`main.tex`, Theorem 3.2). -/
def IsMu11LocalAutMatrix (B : Matrix (Fin n) (Fin n) F) : Prop := (∀ i j : Fin n, i.1 < j.1 → i.1 +
    2 ≠ n → B i j = 0) ∧ (∀ j : Fin n, 0 < j.1 → j.1 + 1 < n → B ⟨n - 1, by have := j.2; omega⟩ j =
    0) ∧ ∀ k : Fin n, B k k ≠ 0
private lemma filLocal_isMu11 (hn : 3 < n) {Φ : FMod F n α 0 →ₗ[F] FMod F n α 0} (hΦ :
    IsLocalAutomorphism F (FMod F n α 0) Φ) : IsMu11LocalAutMatrix (fMat Φ) := by
  refine ⟨fun i j hij hi2 ↦ ?_, fun j hj0 hjn ↦ filLocal_row hn hΦ hj0 hjn, filLocal_diag hn hΦ⟩
  by_cases hj : j.1 + 1 < n <;> [exact filLocal_up hn hΦ hij hj;
    exact (congrArg (fMat Φ i) (Fin.ext (by dsimp; omega))).trans (filLocal_col_g0 hn hΦ (by omega)
      hi2)]
/-- **Theorem 3.2** (`\label{1.1}`, `main.tex:403-416`): local automorphisms of $\mu_{1,1}$. -/
theorem mu11_isLocalAutomorphism_iff (hn : 3 < n) [IsAlgClosed F] [CharZero F] (Φ : Mu11 F n →ₗ[F]
    Mu11 F n) : IsLocalAutomorphism F (Mu11 F n) Φ ↔ IsMu11LocalAutMatrix (filiformMatrix Φ) := by
  refine ⟨filLocal_isMu11 hn, ?_⟩; rintro ⟨hup_all, hrow, hdiag⟩; have hup : IsFilUp Φ :=
    fun i j hij hj ↦ hup_all i j hij (by omega); have hcol : ∀ i : Fin n, i.1 + 2 < n →
    fMat Φ i (iL hn) = 0 := fun i hi ↦ hup_all i (iL hn) (by dsimp; omega) (by omega); rw
    [isLocalAutomorphism_iff]; intro x; by_cases hx0 : x.coords (i0 hn) ≠ 0
  · exact fil_aut_x0_ne hn Φ hup (fun i hi ↦ hcol i (by omega)) (hdiag _) x hx0 1 one_ne_zero
      (by ring) (by ring)
  · have hx0 := not_ne_iff.mp hx0; by_cases hxn : x.coords (iL hn) = 0
    · refine fil_aut_xn_eq0 hn Φ hup hrow x hx0 (fun _ _ ↦ by simp [hxn]) fun m _ _ ↦ ?_; obtain
        ⟨a₀, ha₀, hpow⟩ := algClosed_pow_ne_zero (hdiag m) (by omega : 0 < m.1 + 1); exact ⟨a₀, 1,
        ha₀, one_ne_zero, hpow, (by ring), (by ring), (by simp [hxn])⟩
    · refine fil_aut_g0_xn_ne hn Φ hup hcol hrow (hdiag _) x hx0 hxn ⟨1, one_ne_zero, (by ring)⟩
        fun m _ _ ↦ ?_; obtain ⟨a₀, ha₀, hpow⟩ := algClosed_pow_ne_zero (hdiag m)
        (by omega : 0 < m.1 + 1); exact ⟨a₀, ha₀, hpow, (by ring)⟩
/-- **Errata Counterexample to Theorem 3.2**: zero map on $\mu_{1,1}$ ($n > 3$). -/
theorem mu11_not_isLocalAutomorphism_zero (hn : 3 < n) :
    (∀ i j : Fin n, i.1 < j.1 → i.1 + 2 ≠ n →
      filiformMatrix (0 : Mu11 F n →ₗ[F] Mu11 F n) i j = 0) ∧
    (∀ j : Fin n, 0 < j.1 → j.1 + 1 < n →
      filiformMatrix (0 : Mu11 F n →ₗ[F] Mu11 F n) ⟨n - 1, by omega⟩ j = 0) ∧
    ¬ IsLocalAutomorphism F (Mu11 F n) (0 : Mu11 F n →ₗ[F] Mu11 F n) := by
  refine ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun h ↦ ?_⟩; rw [isLocalAutomorphism_iff] at h
  obtain ⟨ψ, hψ⟩ := h (fE F n 0 0 (i0 hn))
  have he0 : fE F n 0 0 (i0 hn) = 0 := ψ.injective (hψ.symm.trans (map_zero ψ).symm)
  exact (one_ne_zero : (1 : F) ≠ 0)
    (by simpa [FiliformModel.e_coords] using congrArg (fun u : Mu11 F n ↦ u.coords (i0 hn)) he0)
/-- Matrix characterization for local automorphisms of $\mu_{1,2}$ (`main.tex`, Theorem 3.3). -/
def IsMu12LocalAutMatrix (B : Matrix (Fin n) (Fin n) F) : Prop := (∀ i j : Fin n, i.1 < j.1 → j.1 +
    1 < n → B i j = 0) ∧ (∀ i : Fin n, i.1 + 3 < n → B i ⟨n - 1, by have := i.2; omega⟩ = 0) ∧ (∀ j
    : Fin n, 0 < j.1 → j.1 + 1 < n → B ⟨n - 1, by have := j.2; omega⟩ j = 0) ∧ (∀ k : Fin n, B k k ≠
    0) ∧ ∀ m : Fin n, 0 < m.1 → m.1 + 3 < n → ∃ a₀ : F, a₀ ≠ 0 ∧ a₀ ^ (m.1 + 1) = B m m ∧ a₀ ^ (n -
    1) = (B ⟨n - 1, by have := m.2; omega⟩ ⟨n - 1, by have := m.2; omega⟩) ^ 2
/-- **Theorem 3.3** (`\label{1.2}`, `main.tex:509-522`): local automorphisms of $\mu_{1,2}$. -/
theorem mu12_isLocalAutomorphism_iff (hn : 3 < n) [IsAlgClosed F] [CharZero F] (Φ : Mu12 F n →ₗ[F]
    Mu12 F n) : IsLocalAutomorphism F (Mu12 F n) Φ ↔ IsMu12LocalAutMatrix (filiformMatrix Φ) := by
  constructor
  · intro hΦ; refine ⟨fun i j hij hj ↦ filLocal_up hn hΦ hij hj, fun i hi ↦ filLocal_col hn hΦ hi,
      fun j hj0 hjn ↦ filLocal_row hn hΦ hj0 hjn, filLocal_diag hn hΦ, fun m hm0 hm3 ↦ ?_⟩; obtain
      ⟨a₀, b_n, ha₀, _, hpow_m, hbn_eq, _, h3⟩ := filLocal_pair hn hΦ hm0 (Or.inl hm3); exact ⟨a₀,
      ha₀, hpow_m, (by subst hbn_eq; linear_combination -h3)⟩
  · rintro ⟨hup, hcol, hrow, hdiag, hcompat⟩; rw [isLocalAutomorphism_iff]; intro x; by_cases hx0 :
      x.coords (i0 hn) ≠ 0
    · obtain ⟨b_n, hbn, hbn_pow⟩ := algClosed_pow_ne_zero (pow_ne_zero (n - 1) (hdiag (i0 hn)))
        (by decide : 0 < 2); exact fil_aut_x0_ne hn Φ hup hcol (hdiag _) x hx0 b_n hbn (by ring)
        (by rw [one_mul, one_mul, hbn_pow])
    · have hx0 := not_ne_iff.mp hx0; by_cases hxn : x.coords (iL hn) = 0
      · refine fil_aut_xn_eq0 hn Φ hup hrow x hx0 (fun _ _ ↦ by simp [hxn]) fun m _ _ ↦ ?_; obtain
          ⟨a₀, ha₀, hpow⟩ := algClosed_pow_ne_zero (hdiag m) (by omega : 0 < m.1 + 1); obtain ⟨b_n,
          hbn, hbn_pow⟩ := algClosed_pow_ne_zero (pow_ne_zero (n - 1) ha₀) (by decide : 0 < 2);
          exact ⟨a₀, b_n, ha₀, hbn, hpow, (by ring), (by rw [one_mul, one_mul, hbn_pow]),
          (by simp [hxn])⟩
      · obtain ⟨a₀_def, ha₀_def, ha₀_def_pow⟩ := algClosed_pow_ne_zero (pow_ne_zero 2 (hdiag
          (iL hn))) (by omega : 0 < n - 1); refine fil_aut_g1_xn_ne hn Φ hup hcol hrow (hdiag _) x
          hx0 hxn ⟨a₀_def, ha₀_def, (by ring), ha₀_def_pow.symm⟩ fun m hm0 hm3 ↦ ?_; obtain ⟨a₀,
          ha₀, hpow_m, hpow_n⟩ := hcompat m hm0 hm3; exact ⟨a₀, ha₀, hpow_m, (by ring), hpow_n.symm⟩
/-- **Theorem 3.3 for $n = 4$**: diagonal compatibility in `IsMu12LocalAutMatrix` is vacuous. -/
theorem mu12_isLocalAutomorphism_dim_four_iff (Φ : Mu12 F 4 →ₗ[F] Mu12 F 4) [IsAlgClosed F]
    [CharZero F] : IsLocalAutomorphism F (Mu12 F 4) Φ ↔ (∀ i j : Fin 4, i.1 < j.1 → j.1 + 1 < 4 →
    filiformMatrix Φ i j = 0) ∧ filiformMatrix Φ 0 3 = 0 ∧ (∀ j : Fin 4, 0 < j.1 → j.1 + 1 < 4 →
    filiformMatrix Φ 3 j = 0) ∧ ∀ k : Fin 4, filiformMatrix Φ k k ≠ 0 := by
  rw [mu12_isLocalAutomorphism_iff (by decide : 3 < 4), IsMu12LocalAutMatrix]; refine ⟨fun ⟨h1, h2,
    h3, h4, _⟩ ↦ ⟨h1, h2 0 (by decide), h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, fun i hi ↦ ?_, h3, h4,
    fun m hm0 hm3 ↦ (by omega)⟩⟩; rw [show i = 0 from Fin.ext (by omega)]; exact h2
/-- **Errata Counterexample 1 to Theorem 3.3**: automorphism of $\mu_{1,2}$ ($b_{n-2,n} \ne 0$). -/
theorem mu12_automorphism_has_nonzero_col_last_n2 (hn : 3 < n) : ∃ Φ : Mu12 F n →ₗ[F]
    Mu12 F n, IsLocalAutomorphism F (Mu12 F n) Φ ∧ filiformMatrix Φ ⟨n - 3, by omega⟩
    ⟨n - 1, by omega⟩ ≠ 0 := by
  let a : Fin n → F := fun i ↦ if i.1 = 0 ∨ i.1 + 1 = n then 1 else 0; have ha0 : a (i0 hn) = 1 :=
    (by dsimp [a]); have han : a (iL hn) = 1 :=
    (by dsimp [a]; rw [ite_eq_left_iff.mpr (fun h ↦ (h (Or.inr (by omega))).elim)]); let ψ : Mu12 F
    n ≃ₙₐ[F] Mu12 F n := fAut hn a (-1) 0 1 0 1 (by rw [ha0]; exact one_ne_zero) one_ne_zero
    (by rw [ha0, han]; ring) (by ring) (by rw [ha0]; ring); refine ⟨(toLE ψ).toLinearMap,
    isLocalAutomorphism_of_equiv ψ, ?_⟩; rw [fMat_app, filiformAutomorphismOfParams_toLinearMap,
    filEnd_e_last hn]; dsimp; simp only [show n - 3 + 3 = n by omega, show ¬ (n - 3 + 2 = n) by
    omega, show ¬ (n - 3 + 1 = n) by omega, ↓reduceIte, add_zero]; exact neg_ne_zero.mpr one_ne_zero
private def filiformDiagEnd {α γ : R} (d : Fin n → R) : FMod R n α γ →ₗ[R] FMod R n α γ where
  toFun x := ⟨fun i ↦ d i * x.coords i⟩
  map_add' x y := by ext i; change d i * (x.coords i + y.coords i) = d i * _ + d i * _; ring
  map_smul' r x := by ext i; change d i * (r * x.coords i) = r * (d i * x.coords i); ring
private lemma filMat_diagEnd {α γ : R} (d : Fin n → R) (i j : Fin n) :
    fMat (filiformDiagEnd (α := α) (γ := γ) d) i j = if i = j then d i else 0 := by
  rw [fMat_app]; change d i * (fE R n α γ j).coords i = _; rw [FiliformModel.e_coords]; split_ifs
    <;> ring
/-- **Errata Counterexample 2 to Theorem 3.3**: $\mathrm{diag}(1,2,1,1,1)$ on $\mu_{1,2}$. -/
theorem mu12_not_isLocalAutomorphism_diag_incompatible_dim_five [CharZero F] : ∃ Φ : Mu12 F 5 →ₗ[F]
    Mu12 F 5, (∀ i j : Fin 5, i ≠ j → filiformMatrix Φ i j = 0) ∧ (∀ k : Fin 5, filiformMatrix Φ k k
    ≠ 0) ∧ ¬ IsLocalAutomorphism F (Mu12 F 5) Φ := by
  let d : Fin 5 → F := fun i ↦ if i.1 = 1 then 2 else 1; refine ⟨filiformDiagEnd d, fun i j hij ↦
    (by rw [filMat_diagEnd, ite_r fun h ↦ (hij h).elim]), fun k ↦ ?_, fun hΦ ↦ ?_⟩
  · rw [filMat_diagEnd]; simp only [d, ↓reduceIte]; split_ifs <;> [exact two_ne_zero; exact
      one_ne_zero]
  · obtain ⟨a₀, b_n, _, _, ha₀2, hbn_eq, _, h3⟩ := filLocal_pair (by decide : 3 < 5) hΦ (m :=
      ⟨1, by decide⟩) (by decide) (Or.inl (by decide)); rw [filMat_diagEnd] at ha₀2 hbn_eq; change
      a₀ ^ 2 = 2 at ha₀2; change b_n = 1 at hbn_eq; change (1 : F) * b_n ^ 2 = 1 * a₀ ^ 4 at h3
    exact (Nat.cast_ne_zero.mpr (by decide : 3 ≠ 0))
      (by linear_combination -h3 - (a₀ ^ 2 + 2) * ha₀2 + (b_n + 1) * hbn_eq : (3 : F) = 0)
/-- Matrix characterization for local automorphisms of $\mu_{1,3}$ (`main.tex`, Theorem 3.4). -/
def IsMu13LocalAutMatrix (B : Matrix (Fin n) (Fin n) F) : Prop := IsMu11LocalAutMatrix B ∧ ∀ m : Fin
    n, 0 < m.1 → m.1 + 2 < n → ∃ a₀ : F, a₀ ≠ 0 ∧ a₀ ^ (m.1 + 1) = B m m ∧ a₀ ^ (n - 2) = B
    ⟨n - 1, by have := m.2; omega⟩ ⟨n - 1, by have := m.2; omega⟩
/-- **Theorem 3.4** (`\label{1.3}`, `main.tex:629-642`): local automorphisms of $\mu_{1,3}$. -/
theorem mu13_isLocalAutomorphism_iff (hn : 3 < n) [IsAlgClosed F] [CharZero F] (Φ : Mu13 F n →ₗ[F]
    Mu13 F n) : IsLocalAutomorphism F (Mu13 F n) Φ ↔ IsMu13LocalAutMatrix (filiformMatrix Φ) := by
  have hpow_split (a₀ : F) : a₀ ^ (n - 1) = a₀ * a₀ ^ (n - 2) :=
    (by rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]); constructor
  · intro hΦ; refine ⟨filLocal_isMu11 hn hΦ, fun m hm0 hm2 ↦ ?_⟩; obtain ⟨a₀, b_n, ha₀, _, hpow_m,
      hbn_eq, h2, _⟩ := filLocal_pair hn hΦ hm0 (Or.inr ⟨rfl, hm2⟩); exact ⟨a₀, ha₀, hpow_m,
      (mul_left_cancel₀ ha₀ (by rw [← hpow_split]; linear_combination -h2)).trans hbn_eq⟩
  · rintro ⟨⟨hup_all, hrow, hdiag⟩, hcompat⟩; have hup : IsFilUp Φ := fun i j hij hj ↦ hup_all i j
      hij (by omega); have hcol : ∀ i : Fin n, i.1 + 2 < n → fMat Φ i (iL hn) = 0 := fun i hi ↦
      hup_all i (iL hn) (by dsimp; omega) (by omega); rw [isLocalAutomorphism_iff]; intro x;
      by_cases hx0 : x.coords (i0 hn) ≠ 0
    · let a₀ := fMat Φ (i0 hn) (i0 hn); exact fil_aut_x0_ne hn Φ hup (fun i hi ↦ hcol i (by omega))
        (hdiag _) x hx0 (a₀ ^ (n - 2)) (pow_ne_zero _ (hdiag _)) (by rw [hpow_split]; ring)
        (by ring)
    · have hx0 := not_ne_iff.mp hx0; by_cases hxn : x.coords (iL hn) = 0
      · refine fil_aut_xn_eq0 hn Φ hup hrow x hx0 (fun _ _ ↦ by simp [hxn]) fun m _ _ ↦ ?_; obtain
          ⟨a₀, ha₀, hpow⟩ := algClosed_pow_ne_zero (hdiag m) (by omega : 0 < m.1 + 1); exact ⟨a₀, a₀
          ^ (n - 2), ha₀, pow_ne_zero _ ha₀, hpow, (by rw [hpow_split]; ring), (by ring),
          (by simp [hxn])⟩
      · obtain ⟨a₀_def, ha₀_def, ha₀_def_pow⟩ := algClosed_pow_ne_zero (hdiag (iL hn))
          (by omega : 0 < n - 2); refine fil_aut_g0_xn_ne hn Φ hup hcol hrow (hdiag _) x hx0 hxn
          ⟨a₀_def, ha₀_def, (by rw [hpow_split, ha₀_def_pow]; ring)⟩ fun m hm0 hm2 ↦ ?_; obtain ⟨a₀,
          ha₀, hpow_m, hpow_n⟩ := hcompat m hm0 hm2; exact ⟨a₀, ha₀, hpow_m,
          (by rw [hpow_split, hpow_n]; ring)⟩
/-- **Errata Counterexample to Theorem 3.4**: $\mathrm{diag}(1,2,1,1)$ on $\mu_{1,3}$ ($n=4$). -/
theorem mu13_not_isLocalAutomorphism_diag_incompatible_dim_four [CharZero F] : ∃ Φ : Mu13 F 4 →ₗ[F]
    Mu13 F 4, IsMu11LocalAutMatrix (filiformMatrix Φ) ∧ ¬ IsLocalAutomorphism F (Mu13 F 4) Φ := by
  let d : Fin 4 → F := fun i ↦ if i.1 = 1 then 2 else 1; refine ⟨filiformDiagEnd d, ⟨fun i j hij _ ↦
    (by rw [filMat_diagEnd, ite_r fun h ↦ (by subst h; omega)]), fun j _ hjn ↦
    (by rw [filMat_diagEnd, ite_r (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)]),
    fun k ↦ ?_⟩, fun hΦ ↦ ?_⟩
  · rw [filMat_diagEnd]; simp only [d, ↓reduceIte]; split_ifs <;> [exact two_ne_zero; exact
      one_ne_zero]
  · obtain ⟨a₀, b_n, ha₀, _, ha₀2, hbn_eq, h2, _⟩ := filLocal_pair (by decide : 3 < 4) hΦ (m :=
      ⟨1, by decide⟩) (by decide) (Or.inr ⟨rfl, by decide⟩); rw [filMat_diagEnd] at ha₀2 hbn_eq;
      change a₀ ^ 2 = 2 at ha₀2; change b_n = 1 at hbn_eq; change (1 : F) * a₀ * b_n = 1 * a₀ ^ 3
      at h2; exact one_ne_zero (mul_left_cancel₀ ha₀
      (by linear_combination -h2 - a₀ * ha₀2 + a₀ * hbn_eq) : (1 : F) = 0)
/-- Matrix characterization for local automorphisms of $\mu_{1,4}$ (`main.tex`, Theorem 3.5). -/
def IsMu14LocalAutMatrix (B : Matrix (Fin n) (Fin n) F) : Prop :=
  (∀ i j : Fin n, i.1 < j.1 → j.1 + 1 < n → B i j = 0) ∧
  (∀ i : Fin n, i.1 + 3 < n → B i ⟨n - 1, by have := i.2; omega⟩ = 0) ∧
  (∀ j : Fin n, 0 < j.1 → j.1 + 1 < n → B ⟨n - 1, by have := j.2; omega⟩ j = 0) ∧
  (∀ i : Fin n, i.1 = 0 ∨ i.1 + 1 = n → B i i ^ (n - 3) = 1) ∧
  (∀ m : Fin n, 0 < m.1 → m.1 + 1 < n → ∃ a₀ : F, a₀ ^ (n - 3) = 1 ∧ a₀ ^ (m.1 + 1) = B m m) ∧
  (∀ m : Fin n, 0 < m.1 → m.1 + 3 < n →
    B m m = B ⟨n - 1, by have := m.2; omega⟩ ⟨n - 1, by have := m.2; omega⟩ ^ (m.1 + 1))
private lemma mu14_localAut_diag_root (hn : 3 < n) {Φ : Mu14 F n →ₗ[F] Mu14 F n}
    (hΦ : IsLocalAutomorphism F (Mu14 F n) Φ) (k : Fin n) :
    ∃ a₀ : F, a₀ ^ (n - 3) = 1 ∧
      (k.1 + 1 < n → a₀ ^ (k.1 + 1) = filiformMatrix Φ k k) ∧
      (k.1 + 1 = n → a₀ = filiformMatrix Φ k k) := by
  have : NeZero n := ⟨by omega⟩; rw [isLocalAutomorphism_iff] at hΦ; obtain ⟨ψ, hψ⟩ := hΦ (fE F n 1
    1 k); obtain ⟨a, b_n1, hφ, ha_pow⟩ := (mu14_automorphism_iff hn (toLE ψ).toLinearMap).mp ⟨ψ,
    rfl⟩; have heq : Φ (fE F n 1 1 k) = fEnd a (-a (iL hn)) b_n1 (a (i0 hn)) 1 1 (fE F n 1 1 k) :=
    (by rw [hψ, ← nonUnitalAlgEquivToLinearEquiv_apply, ← LinearEquiv.coe_toLinearMap, hφ]); have
    hpow (a₀ : F) : a₀ ^ (n - 1) = a₀ ^ 2 * a₀ ^ (n - 3) :=
    (by rw [← pow_add, show 2 + (n - 3) = n - 1 by omega]); have h1 : a (i0 hn) * (-a (iL hn)) + 1 *
    a (iL hn) * a (i0 hn) = 0 := (by ring); have h2 : (1 : F) * a (i0 hn) * a (i0 hn) = 1 * a
    (i0 hn) ^ (n - 1) := (by rw [hpow, ha_pow]; ring); refine ⟨a (i0 hn), ha_pow, fun hk ↦ ?_,
    fun hk ↦ ?_⟩
  · rw [fMat_app, heq, filEnd_e_lt hn a _ b_n1 _ 1 1 h1 h2 (by linear_combination h2) hk hk,
      ite_r (fun h ↦ by omega), add_zero, hPC_diag]; rfl
  · rw [fMat_app, heq, show k = (iL hn) from Fin.ext (by dsimp; omega), filEnd_e_last_self hn]
/-- **Theorem 3.5** (`\label{1.4}`, `main.tex:645-658`): exact characterization of local
automorphisms of $\mu_{1,4}$ for $n > 3$ over any field of characteristic zero. -/
theorem mu14_isLocalAutomorphism_iff (hn : 3 < n) [CharZero F] (Φ : Mu14 F n →ₗ[F] Mu14 F n) :
    IsLocalAutomorphism F (Mu14 F n) Φ ↔ IsMu14LocalAutMatrix (filiformMatrix Φ) := by
  have hpow (a₀ : F) : a₀ ^ (n - 1) = a₀ ^ 2 * a₀ ^ (n - 3) :=
    (by rw [← pow_add, show 2 + (n - 3) = n - 1 by omega])
  have hne_of_pow (a₀ : F) (h : a₀ ^ (n - 3) = 1) : a₀ ≠ 0 := fun h0 ↦
    zero_ne_one (by rw [h0, zero_pow (by omega)] at h; exact h)
  constructor
  · intro hΦ; refine ⟨fun i j hij hj ↦ filLocal_up hn hΦ hij hj, fun i hi ↦ filLocal_col hn hΦ hi,
      fun j hj0 hjn ↦ filLocal_row hn hΦ hj0 hjn, fun i hi ↦ ?_, fun m _ hmn ↦ ?_,
      fun m hm0 hm3 ↦ ?_⟩
    · obtain ⟨a₀, ha₀, hlt, heq⟩ := mu14_localAut_diag_root hn hΦ i
      rcases hi with h0 | hl
      · rw [← hlt (by omega), h0, pow_one]; exact ha₀
      · rw [← heq hl]; exact ha₀
    · obtain ⟨a₀, ha₀, hlt, _⟩ := mu14_localAut_diag_root hn hΦ m; exact ⟨a₀, ha₀, hlt hmn⟩
    · obtain ⟨a₀, b_n, _, hbn, hpow_m, hbn_eq, h2, h3⟩ := filLocal_pair hn hΦ hm0 (Or.inl hm3)
      have hba : b_n = a₀ := mul_left_cancel₀ hbn (by linear_combination h3 - h2)
      rw [← hpow_m, ← hba, hbn_eq]
  · rintro ⟨hup, hcol, hrow, hend, hmid, hcompat⟩; rw [isLocalAutomorphism_iff]; intro x
    by_cases hx0 : x.coords (i0 hn) ≠ 0
    · let a₀ := fMat Φ (i0 hn) (i0 hn)
      have ha_pow : a₀ ^ (n - 3) = 1 := hend (i0 hn) (Or.inl rfl)
      have ha₀ : a₀ ≠ 0 := hne_of_pow a₀ ha_pow
      exact fil_aut_x0_ne hn Φ hup hcol ha₀ x hx0 a₀ ha₀
        (by rw [hpow, ha_pow]; ring) (by rw [hpow, ha_pow]; ring)
    · have hx0 := not_ne_iff.mp hx0; by_cases hxn : x.coords (iL hn) = 0
      · refine fil_aut_xn_eq0 hn Φ hup hrow x hx0 (fun _ _ ↦ by simp [hxn]) fun m hm0 hmn ↦ ?_
        obtain ⟨a₀, ha_pow, hpow_m⟩ := hmid m hm0 hmn; have ha₀ : a₀ ≠ 0 := hne_of_pow a₀ ha_pow
        exact ⟨a₀, a₀, ha₀, ha₀, hpow_m, (by rw [hpow, ha_pow]; ring),
          (by rw [hpow, ha_pow]; ring), (by simp [hxn])⟩
      · let b_n := fMat Φ (iL hn) (iL hn)
        have hb_pow : b_n ^ (n - 3) = 1 := hend (iL hn) (Or.inr (by dsimp; omega))
        have hbn : b_n ≠ 0 := hne_of_pow b_n hb_pow
        exact fil_aut_g1_xn_ne hn Φ hup hcol hrow hbn x hx0 hxn
          ⟨b_n, hbn, (by rw [hpow, hb_pow]; ring), (by rw [hpow, hb_pow]; ring)⟩
          fun m hm0 hm3 ↦ ⟨b_n, hbn, (hcompat m hm0 hm3).symm,
            (by rw [hpow, hb_pow]; ring), (by rw [hpow, hb_pow]; ring)⟩
/-- Sufficiency of unit-diagonal matrices for local automorphisms of $\mu_{1,4}$ ($n > 3$). -/
theorem mu14_isLocalAutomorphism_of_unitDiag (hn : 3 < n) [CharZero F] (Φ : Mu14 F n →ₗ[F] Mu14 F n)
    (hup : ∀ i j : Fin n, i.1 < j.1 → j.1 + 1 < n → filiformMatrix Φ i j = 0) (hcol : ∀ i : Fin n,
    i.1 + 3 < n → filiformMatrix Φ i ⟨n - 1, by omega⟩ = 0) (hrow : ∀ j : Fin n, 0 < j.1 → j.1 + 1 <
    n → filiformMatrix Φ ⟨n - 1, by omega⟩ j = 0) (hdiag : ∀ k : Fin n, filiformMatrix Φ k k = 1) :
    IsLocalAutomorphism F (Mu14 F n) Φ :=
  (mu14_isLocalAutomorphism_iff hn Φ).mpr ⟨hup, hcol, hrow, fun i _ ↦ by rw [hdiag, one_pow],
    fun m _ _ ↦ ⟨1, one_pow _, by rw [hdiag, one_pow]⟩, fun m _ _ ↦ by rw [hdiag, hdiag, one_pow]⟩
/-- Every local automorphism of $\mu_{1,4}$ ($n > 3$) satisfies $B_{k,k}^{n-3} = 1$. -/
theorem mu14_localAutomorphism_diag_pow_eq_one (hn : 3 < n) {Φ : Mu14 F n →ₗ[F] Mu14 F n} (hΦ :
    IsLocalAutomorphism F (Mu14 F n) Φ) (k : Fin n) : filiformMatrix Φ k k ^ (n - 3) = 1 := by
  obtain ⟨a₀, ha_pow, hlt, heq⟩ := mu14_localAut_diag_root hn hΦ k
  by_cases hk : k.1 + 1 < n
  · rw [← hlt hk, ← pow_mul, mul_comm, pow_mul, ha_pow, one_pow]
  · rw [← heq (by omega)]; exact ha_pow
/-- **Theorem 3.5 for $n = 4$** (`\label{1.4}`, `main.tex:645-658`) for $\mu_{1,4}$. -/
theorem mu14_isLocalAutomorphism_dim_four_iff (Φ : Mu14 F 4 →ₗ[F] Mu14 F 4) [CharZero F] :
    IsLocalAutomorphism F (Mu14 F 4) Φ ↔ (∀ i j : Fin 4, i.1 < j.1 → j.1 + 1 < 4 → filiformMatrix Φ
    i j = 0) ∧ filiformMatrix Φ 0 3 = 0 ∧ (∀ j : Fin 4, 0 < j.1 → j.1 + 1 < 4 → filiformMatrix Φ 3 j
    = 0) ∧ ∀ k : Fin 4, filiformMatrix Φ k k = 1 := by
  refine ⟨fun hΦ ↦ ⟨fun i j hij hj ↦ filLocal_up (by decide) hΦ hij hj, filLocal_col
    (by decide : 3 < 4) hΦ (i := 0) (by decide), fun j hj0 hjn ↦ filLocal_row (by decide) hΦ hj0
    hjn, fun k ↦ (by simpa using mu14_localAutomorphism_diag_pow_eq_one (by decide : 3 < 4) hΦ k)⟩,
    fun ⟨hup, hcol0, hrow, hdiag⟩ ↦ mu14_isLocalAutomorphism_of_unitDiag (by decide) Φ hup
    (fun i hi ↦ by rw [show i = 0 from Fin.ext (by omega)]; exact hcol0) hrow hdiag⟩
/-- **Errata Counterexample 1 to Theorem 3.5**: $\mathrm{diag}(2, 1, \dots, 1)$ on $\mu_{1,4}$. -/
theorem mu14_not_isLocalAutomorphism_diag_two (hn : 3 < n) [CharZero F] :
    ∃ Φ : Mu14 F n →ₗ[F] Mu14 F n, IsMu11LocalAutMatrix (filiformMatrix Φ) ∧
      filiformMatrix Φ ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ = 1 ∧
      ¬ IsLocalAutomorphism F (Mu14 F n) Φ := by
  let d : Fin n → F := fun i ↦ if i.1 = 0 then 2 else 1
  refine ⟨filiformDiagEnd d, ⟨fun i j hij _ ↦ ?_, fun j _ hjn ↦ ?_, fun k ↦ ?_⟩, ?_, fun hΦ ↦ ?_⟩
  · rw [filMat_diagEnd, ite_r (fun h ↦ by subst h; omega)]
  · rw [filMat_diagEnd, ite_r (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)]
  · rw [filMat_diagEnd]; simp only [d, ↓reduceIte]; split_ifs <;> [exact two_ne_zero; exact
      one_ne_zero]
  · rw [filMat_diagEnd]; simp only [d, ↓reduceIte]; exact ite_r (by omega)
  · have h1 := mu14_localAutomorphism_diag_pow_eq_one hn hΦ (i0 hn); rw [filMat_diagEnd] at h1
    change (2 : F) ^ (n - 3) = 1 at h1
    have hnat : ((2 ^ (n - 3) : ℕ) : F) = ((1 : ℕ) : F) := by simpa using h1
    exact Nat.ne_of_gt (Nat.one_lt_pow (by omega) (by decide : 1 < 2)) (Nat.cast_injective hnat)
/-- **Errata Counterexample 2 to Theorem 3.5**: automorphism of $\mu_{1,4}$ ($b_{n-2,n} \ne 0$). -/
theorem mu14_automorphism_has_nonzero_col_last_n2 (hn : 3 < n) :
    ∃ Φ : Mu14 F n →ₗ[F] Mu14 F n, IsLocalAutomorphism F (Mu14 F n) Φ ∧
      filiformMatrix Φ ⟨n - 3, by omega⟩ ⟨n - 1, by omega⟩ ≠ 0 := by
  let a : Fin n → F := fun i ↦ if i.1 = 0 ∨ i.1 + 1 = n then 1 else 0; have ha0 : a (i0 hn) = 1 :=
    (by dsimp [a]); have han : a (iL hn) = 1 :=
    (by dsimp [a]; rw [ite_eq_left_iff.mpr (fun h ↦ (h (Or.inr (by omega))).elim)]); let ψ : Mu14 F
    n ≃ₙₐ[F] Mu14 F n := fAut hn a (-1) 0 1 1 1 (by rw [ha0]; exact one_ne_zero) one_ne_zero
    (by rw [ha0, han]; ring) (by rw [ha0]; ring) (by rw [ha0]; ring); refine ⟨(toLE ψ).toLinearMap,
    isLocalAutomorphism_of_equiv ψ, ?_⟩; rw [fMat_app, filiformAutomorphismOfParams_toLinearMap,
    filEnd_e_last hn]; dsimp; simp only [show n - 3 + 3 = n by omega, show ¬ (n - 3 + 2 = n) by
    omega, show ¬ (n - 3 + 1 = n) by omega, ↓reduceIte, add_zero]; exact neg_ne_zero.mpr one_ne_zero
/-! ### 5. Remark 3.6 (`main.tex`, lines 661–677): Existence of Proper Local Automorphisms -/
/-- **Remark 3.6 for $\mu_0$** (`main.tex:661-677`): $\mu_0$ admits a proper local automorphism
for every $n > 1$. -/
theorem exists_isProperLocalAutomorphism_mu0 (hn : 1 < n) [CharZero F] : ∃ Φ : Mu0 F n →ₗ[F] Mu0 F
    n, IsProperLocalAutomorphism F (Mu0 F n) Φ := by
  let d : Fin n → F := fun i ↦ if i.1 = 1 then 4 else 1
  let Φ : Mu0 F n →ₗ[F] Mu0 F n :=
    { toFun := fun x ↦ ⟨fun k ↦ d k * x.coords k⟩
      map_add' := fun x y ↦ (by ext k; simp [Mu0.add_coords, mul_add])
      map_smul' := fun r x ↦ (by ext k; simp [Mu0.smul_coords]; ring) }
  have hmat (i j : Fin n) : mu0Matrix Φ i j = if i = j then d i else 0 := by
    rw [mu0Matrix_apply]; simp [Φ, Mu0.e_coords]
  refine ⟨Φ, isProperLocalAutomorphism_iff.mpr ⟨mu0_localAut_of_diag_pow Φ
    (fun i j hij ↦ by rw [hmat, ite_r (fun h ↦ by subst h; omega)]) (fun k ↦ ?_), ?_⟩⟩
  · rw [hmat]; simp only [↓reduceIte]; by_cases hk : k.1 = 1
    · refine ⟨2, two_ne_zero, ?_⟩; simp only [d, hk, ↓reduceIte]; norm_num
    · refine ⟨1, one_ne_zero, ?_⟩; simp only [d, hk, ↓reduceIte, one_pow]
  · rintro ⟨ψ, hψ⟩; have happly (x : Mu0 F n) : ψ x = Φ x :=
      (by rw [← nonUnitalAlgEquivToLinearEquiv_apply, ← LinearEquiv.coe_toLinearMap, hψ])
    let i_0 : Fin n := ⟨0, by omega⟩; let i_1 : Fin n := ⟨1, by omega⟩
    have he0 : Φ (Mu0.e F n i_0) = Mu0.e F n i_0 := by
      ext k; simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Mu0.e_coords, d]
      split_ifs with h1 h2 <;> first | (subst h2; dsimp [i_0] at h1; omega) | ring
    have hmul : Mu0.e F n i_0 * Mu0.e F n i_0 = Mu0.e F n i_1 := by
      rw [Mu0.e_mul_e_of_lt (by dsimp [i_0]; omega)]; congr 1
    have he1 : Φ (Mu0.e F n i_1) = Mu0.e F n i_1 := by
      rw [← happly, ← hmul, map_mul, happly, he0, hmul]
    have hc := congrArg (fun u : Mu0 F n ↦ u.coords i_1) he1
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Mu0.e_coords, ↓reduceIte, d, i_1] at hc
    norm_num at hc
private lemma properLocal_filiform (hn : 3 < n) [CharZero F] (α γ : F) : ∃ Φ : FMod F n α γ →ₗ[F]
    FMod F n α γ, IsProperLocalAutomorphism F (FMod F n α γ) Φ := by
  let i_0 : Fin n := (i0 hn); let i_1 : Fin n := ⟨1, by omega⟩; let i_2 : Fin n := ⟨2, by omega⟩
  let Φ : FMod F n α γ →ₗ[F] FMod F n α γ :=
    { toFun := fun x ↦ x + x.coords i_1 • fE F n α γ i_2
      map_add' := fun x y ↦ (by ext k; simp [fAdd_c, FiliformModel.smul_coords]; split_ifs <;> ring)
      map_smul' := fun r x ↦ (by ext k; simp [fAdd_c, FiliformModel.smul_coords]) }; have hmat (i j
    : Fin n) : fMat Φ i j = (if i.1 = j.1 then 1 else 0) + (if 1 = j.1 then 1 else 0) * (if i.1 = 2
    then 1 else 0) := (by
    rw [fMat_app]; simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, fAdd_c, FiliformModel.smul_coords,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, FiliformModel.e_coords, Fin.ext_iff, i_1, i_2]);
    have hup : IsFilUp Φ :=
    (by intro i j hij _; rw [hmat]; split_ifs <;> (first | (exfalso; omega) | ring)); have hcol : ∀
    i : Fin n, i.1 + 1 < n → fMat Φ i (iL hn) = 0 :=
    (by intro i hi; rw [hmat]; dsimp; split_ifs <;> (first | (exfalso; omega) | ring)); have hrow :
    IsFilRow hn Φ :=
    (by intro j _ hjn; rw [hmat]; dsimp; split_ifs <;> (first | (exfalso; omega) | ring)); have
    hdiag : ∀ k : Fin n, fMat Φ k k = 1 :=
    (by intro k; rw [hmat]; split_ifs <;> (first | (exfalso; omega) | ring)); refine ⟨Φ,
    isProperLocalAutomorphism_iff.mpr ⟨?_, ?_⟩⟩
  · rw [isLocalAutomorphism_iff]; intro x; by_cases hx0 : x.coords (i0 hn) ≠ 0
    · exact fil_aut_x0_ne hn Φ hup (fun i hi ↦ hcol i (by omega)) (by rw [hdiag]; exact one_ne_zero)
        x hx0 1 one_ne_zero (by rw [hdiag]; ring) (by rw [hdiag]; ring)
    · exact fil_aut_xn_eq0 hn Φ hup hrow x (not_ne_iff.mp hx0)
        (fun i hi ↦ by rw [hcol i hi, zero_mul]) fun m _ _ ↦ ⟨1, 1, one_ne_zero, one_ne_zero,
        (by rw [hdiag, one_pow]), (by ring), (by ring), (by rw [hdiag]; ring)⟩
  · rintro ⟨ψ, hψ⟩; have happly (x : FMod F n α γ) : ψ x = Φ x :=
      (by rw [← nonUnitalAlgEquivToLinearEquiv_apply, ← LinearEquiv.coe_toLinearMap, hψ]); have he0
      : Φ (fE F n α γ i_0) = fE F n α γ i_0 := (by
      ext k; change fMat Φ k i_0 = _; rw [hmat, FiliformModel.e_coords]; simp only [Fin.ext_iff,
        i_0]; dsimp [i_0]; split_ifs <;> (first | (exfalso; omega) | ring)); have hmul : fE F n α γ
      i_0 * fE F n α γ i_0 = fE F n α γ i_1 :=
      (by rw [FiliformModel.e_mul_e_of_lt (by dsimp [i_0]; omega)]; congr 1); have he1 : Φ (fE F n α
      γ i_1) = fE F n α γ i_1 := (by rw [← happly, ← hmul, map_mul, happly, he0, hmul]); have hc :=
      congrArg (fun u : FMod F n α γ ↦ u.coords i_2) he1; change fMat Φ i_2 i_1 = (fE F n α γ
      i_1).coords i_2 at hc ; rw [hmat, FiliformModel.e_coords] at hc ; dsimp [i_1, i_2] at hc ;
      norm_num [Fin.ext_iff] at hc
/-- **Remark 3.6 for $\mu_{1,1}$** (`main.tex`, lines 661–677). -/
theorem exists_isProperLocalAutomorphism_mu11 (hn : 3 < n) [CharZero F] : ∃ Φ : Mu11 F n →ₗ[F] Mu11
    F n, IsProperLocalAutomorphism F (Mu11 F n) Φ := properLocal_filiform hn 0 0
/-- **Remark 3.6 for $\mu_{1,2}$** (`main.tex`, lines 661–677). -/
theorem exists_isProperLocalAutomorphism_mu12 (hn : 3 < n) [CharZero F] : ∃ Φ : Mu12 F n →ₗ[F] Mu12
    F n, IsProperLocalAutomorphism F (Mu12 F n) Φ := properLocal_filiform hn 0 1
/-- **Remark 3.6 for $\mu_{1,3}$** (`main.tex`, lines 661–677). -/
theorem exists_isProperLocalAutomorphism_mu13 (hn : 3 < n) [CharZero F] : ∃ Φ : Mu13 F n →ₗ[F] Mu13
    F n, IsProperLocalAutomorphism F (Mu13 F n) Φ := properLocal_filiform hn 1 0
/-- **Remark 3.6 for $\mu_{1,4}$** (`main.tex`, lines 661–677). -/
theorem exists_isProperLocalAutomorphism_mu14 (hn : 3 < n) [CharZero F] : ∃ Φ : Mu14 F n →ₗ[F] Mu14
    F n, IsProperLocalAutomorphism F (Mu14 F n) Φ := properLocal_filiform hn 1 1
end Papers.arxiv_2305_13720
