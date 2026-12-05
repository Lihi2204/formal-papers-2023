module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Mitrana, Mihaela Păun, "On the
   Degree of Extension of Some Models Defining Non-Regular Languages", arXiv:2309.02749,
   https://arxiv.org/abs/2309.02749, DOI: https://doi.org/10.4204/EPTCS.386.3. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Papers.arxiv_2309_02749.EFADefs
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Rat.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

/-!
# Section 4 (Part 2): Abelian-Group EFA Structure, Stiebe's Trichotomy, and Linear Lower Bound

Structure theorem for finitely generated abelian groups, Stiebe's trichotomy for EFA over abelian
groups, and the `Ω(n)` group memory complexity lower bound for `{a^n b^n | n ≥ 1}` from Section 4
of Victor Mitrana and Mihaela Păun, *"On the Degree of Extension of Some Models Defining
Non-Regular Languages"* (`arXiv:2309.02749`, `main.tex:423-492`).

## Main definitions

* `Papers.arxiv_2309_02749.mulFreeZToUnitsRat`: injective homomorphism `(ℤ^k) →* ℚˣ`.

## Main results

* `fg_commGroup_equiv_free_prod_zmod`: explicit free-plus-finite-cyclic decomposition of any
  finitely generated commutative group.
* `fg_commGroup_equiv_prod_cyclic` (Theorem, `main.tex:423-426`): every finitely generated
  abelian group is a finite direct product of cyclic groups.
* `efa_fold_finite_factor`: folding a finite second factor into the state space of an EFA.
* `efa_abelian_family_trichotomy`, `efa_abelian_trichotomy` (Theorem, `main.tex:430-432`,
  Stiebe Theorem 7): every language accepted by an EFA over an abelian group is regular,
  accepted over `ℤ^k`, or accepted over `ℚˣ`.
* `efa_anbn_gmc_bigOmega` (Theorem `omega`, `main.tex:489-492`): any EFA accepting
  `{a^n b^n | n ≥ 1}` has `gmc_A(n) ∈ Ω(n)`.
-/

public section

namespace Papers.arxiv_2309_02749

/-! ### Structure theorem for finitely generated abelian groups (`main.tex:423-426`) -/

private lemma addCommGroup_surj_equiv_free_prod_zmod :
    ∀ (n : ℕ) {A : Type*} [AddCommGroup A] (f : (Fin n → ℤ) →+ A),
      Function.Surjective f →
      ∃ (r m : ℕ) (d : Fin m → ℕ), (∀ i, 0 < d i) ∧
        Nonempty (A ≃+ (Fin r → ℤ) × ((i : Fin m) → ZMod (d i))) := by
  intro n
  induction n with
  | zero =>
    intro A _ f hf
    have hzero : ∀ a : A, a = 0 := by
      intro a
      rcases hf a with ⟨v, rfl⟩
      have hv : v = 0 := funext fun i ↦ Fin.elim0 i
      rw [hv, map_zero]
    refine ⟨0, 0, Fin.elim0, fun i ↦ Fin.elim0 i, ⟨?_⟩⟩
    exact
      { toFun := fun _ ↦ (0, fun i ↦ Fin.elim0 i)
        invFun := fun _ ↦ 0
        left_inv := fun a ↦ (hzero a).symm
        right_inv := fun ⟨_, _⟩ ↦
          Prod.ext (funext fun i ↦ Fin.elim0 i) (funext fun i ↦ Fin.elim0 i)
        map_add' := fun _ _ ↦ Prod.ext (by simp) (funext fun i ↦ Fin.elim0 i) }
  | succ n ih =>
    intro A _ f hf
    classical
    let S : Set ℕ := { c | 0 < c ∧
      ∃ (g : (Fin (n + 1) → ℤ) →+ A), Function.Surjective g ∧
        ∃ (v : Fin (n + 1) → ℤ) (i : Fin (n + 1)), g v = 0 ∧ (v i).natAbs = c }
    by_cases hS : S.Nonempty
    · have hS' : ∃ c : ℕ, c ∈ S := hS
      let c : ℕ := Nat.find hS'
      have hc_spec : c ∈ S := Nat.find_spec hS'
      have hc_min : ∀ c' < c, c' ∉ S := fun c' hc' ↦ Nat.find_min hS' hc'
      rcases hc_spec with ⟨hc_pos, g, hg_surj, v, i₀, hgv, hvi₀⟩
      have : NeZero c := ⟨Nat.ne_of_gt hc_pos⟩
      -- Step 1: swap coordinate `i₀` to `0` and orient its sign so `v₁ 0 = c`.
      let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i₀
      let eSwap : (Fin (n + 1) → ℤ) ≃+ (Fin (n + 1) → ℤ) :=
        { toFun := fun w j ↦ w (σ j)
          invFun := fun w j ↦ w (σ j)
          left_inv := fun w ↦ funext fun j ↦ by simp [σ]
          right_inv := fun w ↦ funext fun j ↦ by simp [σ]
          map_add' := fun _ _ ↦ rfl }
      let sgn : ℤ := if 0 ≤ v i₀ then 1 else -1
      have hsgn_sq : sgn * sgn = 1 := by dsimp [sgn]; split_ifs <;> norm_num
      have hsgn_vi₀ : sgn * v i₀ = (c : ℤ) := by
        dsimp [sgn]
        split_ifs with hnn
        · rw [one_mul, ← hvi₀, Int.natAbs_of_nonneg hnn]
        · have hneg : v i₀ ≤ 0 := le_of_not_ge hnn
          rw [neg_one_mul, ← hvi₀, Int.ofNat_natAbs_of_nonpos hneg]
      let eSign : (Fin (n + 1) → ℤ) ≃+ (Fin (n + 1) → ℤ) :=
        { toFun := fun w j ↦ if j = 0 then sgn * w j else w j
          invFun := fun w j ↦ if j = 0 then sgn * w j else w j
          left_inv := fun w ↦ funext fun j ↦ by
            by_cases hj : j = 0
            · subst hj; simp [← mul_assoc, hsgn_sq]
            · simp [hj]
          right_inv := fun w ↦ funext fun j ↦ by
            by_cases hj : j = 0
            · subst hj; simp [← mul_assoc, hsgn_sq]
            · simp [hj]
          map_add' := fun w₁ w₂ ↦ funext fun j ↦ by
            by_cases hj : j = 0
            · subst hj; simp [mul_add]
            · simp [hj] }
      let g₁ : (Fin (n + 1) → ℤ) →+ A := g.comp (eSwap.toAddMonoidHom.comp eSign.toAddMonoidHom)
      have hg₁_surj : Function.Surjective g₁ :=
        hg_surj.comp (eSwap.surjective.comp eSign.surjective)
      let v₁ : Fin (n + 1) → ℤ := eSign (eSwap v)
      have hg₁v₁ : g₁ v₁ = 0 := by
        change g (eSwap (eSign (eSign (eSwap v)))) = 0
        have h1 : eSign (eSign (eSwap v)) = eSwap v := eSign.left_inv (eSwap v)
        have h2 : eSwap (eSwap v) = v := eSwap.left_inv v
        rw [h1, h2, hgv]
      have hv₁0 : v₁ 0 = (c : ℤ) := by
        change (if (0 : Fin (n + 1)) = 0 then sgn * v (σ 0) else v (σ 0)) = (c : ℤ)
        simp [σ, hsgn_vi₀]
      -- Step 2: shear coordinates `j ≠ 0` using Euclidean quotients modulo `c`.
      let q : Fin (n + 1) → ℤ := fun j ↦ if j = 0 then 0 else v₁ j / (c : ℤ)
      let eShear : (Fin (n + 1) → ℤ) ≃+ (Fin (n + 1) → ℤ) :=
        { toFun := fun w j ↦ if j = 0 then w 0 else w j + q j * w 0
          invFun := fun w j ↦ if j = 0 then w 0 else w j - q j * w 0
          left_inv := fun w ↦ funext fun j ↦ by
            by_cases hj : j = 0
            · subst hj; simp
            · simp [hj]
          right_inv := fun w ↦ funext fun j ↦ by
            by_cases hj : j = 0
            · subst hj; simp
            · simp [hj]
          map_add' := fun w₁ w₂ ↦ funext fun j ↦ by
            by_cases hj : j = 0
            · subst hj; simp
            · simp only [hj, ↓reduceIte, Pi.add_apply]; ring }
      let g₂ : (Fin (n + 1) → ℤ) →+ A := g₁.comp eShear.toAddMonoidHom
      have hg₂_surj : Function.Surjective g₂ := hg₁_surj.comp eShear.surjective
      let v₂ : Fin (n + 1) → ℤ := eShear.symm v₁
      have hg₂v₂ : g₂ v₂ = 0 := by
        change g₁ (eShear (eShear.symm v₁)) = 0
        rw [eShear.apply_symm_apply, hg₁v₁]
      have hv₂0 : v₂ 0 = (c : ℤ) := by
        change (if (0 : Fin (n + 1)) = 0 then v₁ 0 else v₁ 0 - q 0 * v₁ 0) = (c : ℤ)
        simpa using hv₁0
      have hv₂_tail : ∀ j : Fin (n + 1), j ≠ 0 → v₂ j = 0 := by
        intro j hj
        have hv₂j : v₂ j = v₁ j % (c : ℤ) := by
          change (if j = 0 then v₁ 0 else v₁ j - q j * v₁ 0) = v₁ j % (c : ℤ)
          simp only [hj, ↓reduceIte, q, hv₁0]
          have hdiv := Int.mul_ediv_add_emod (v₁ j) (c : ℤ)
          linarith
        have hrem_nn : 0 ≤ v₂ j :=
          hv₂j ▸ Int.emod_nonneg (v₁ j) (Int.natCast_ne_zero.mpr (NeZero.ne c))
        have hrem_lt : v₂ j < (c : ℤ) :=
          hv₂j ▸ Int.emod_lt_of_pos (v₁ j) (Int.natCast_pos.mpr hc_pos)
        have habs_lt : (v₂ j).natAbs < c := by omega
        by_contra hne
        have habs_pos : 0 < (v₂ j).natAbs := Int.natAbs_pos.mpr hne
        exact hc_min (v₂ j).natAbs habs_lt ⟨habs_pos, g₂, hg₂_surj, v₂, j, hg₂v₂, rfl⟩
      -- Step 3: every kernel element of `g₂` has coordinate `0` divisible by `c`.
      have hdvd : ∀ w : Fin (n + 1) → ℤ, g₂ w = 0 → (c : ℤ) ∣ w 0 := by
        intro w hgw
        let k := w 0 / (c : ℤ)
        let w' : Fin (n + 1) → ℤ := w - k • v₂
        have hgw' : g₂ w' = 0 := by
          simp only [w', map_sub, map_zsmul, hgw, hg₂v₂, smul_zero, sub_self]
        have hw'0 : w' 0 = w 0 % (c : ℤ) := by
          simp only [w', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hv₂0]
          have hdiv := Int.mul_ediv_add_emod (w 0) (c : ℤ)
          linarith
        have hnn : 0 ≤ w' 0 :=
          hw'0 ▸ Int.emod_nonneg (w 0) (Int.natCast_ne_zero.mpr (NeZero.ne c))
        have hlt : w' 0 < (c : ℤ) :=
          hw'0 ▸ Int.emod_lt_of_pos (w 0) (Int.natCast_pos.mpr hc_pos)
        have habs_lt : (w' 0).natAbs < c := by omega
        have hw'0_zero : w' 0 = 0 := by
          by_contra hne
          exact hc_min (w' 0).natAbs habs_lt
            ⟨Int.natAbs_pos.mpr hne, g₂, hg₂_surj, w', 0, hgw', rfl⟩
        exact Int.dvd_of_emod_eq_zero (hw'0.symm.trans hw'0_zero)
      -- Step 4: split `A ≃+ ZMod c × A'` where `A'` is generated by the last `n` coordinates.
      let e₀ : Fin (n + 1) → ℤ := Pi.single 0 1
      let a₀ : A := g₂ e₀
      have hv₂_eq : v₂ = (c : ℤ) • e₀ := by
        funext j
        by_cases hj : j = 0
        · subst hj; simp [e₀, hv₂0]
        · simp [e₀, hj, hv₂_tail j hj]
      have hca₀ : c • a₀ = 0 := by
        have : (c : ℤ) • a₀ = 0 := by
          simpa [a₀, ← map_zsmul, ← hv₂_eq] using hg₂v₂
        simpa [natCast_zsmul] using this
      let tailEmb : (Fin n → ℤ) →+ (Fin (n + 1) → ℤ) :=
        { toFun := fun u ↦ Fin.cons 0 u
          map_zero' := funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j
          map_add' := fun u₁ u₂ ↦ funext fun j ↦ Fin.cases (by simp) (fun _ ↦ rfl) j }
      let A' : AddSubgroup A := (g₂.comp tailEmb).range
      have hA'_surj : Function.Surjective (g₂.comp tailEmb).rangeRestrict :=
        AddMonoidHom.rangeRestrict_surjective _
      have hzmod_add : ∀ x y : ZMod c, (x + y).val • a₀ = x.val • a₀ + y.val • a₀ := by
        intro x y
        rw [ZMod.val_add]
        have hdiv := Nat.mod_add_div (x.val + y.val) c
        have h1 : (x.val + y.val) • a₀ =
            ((x.val + y.val) % c) • a₀ + ((x.val + y.val) / c) • (c • a₀) := by
          calc (x.val + y.val) • a₀
              = ((x.val + y.val) % c + c * ((x.val + y.val) / c)) • a₀ := by rw [hdiv]
            _ = ((x.val + y.val) % c) • a₀ + (c * ((x.val + y.val) / c)) • a₀ := add_nsmul ..
            _ = ((x.val + y.val) % c) • a₀ + ((x.val + y.val) / c) • (c • a₀) := by
              rw [Nat.mul_comm c, mul_nsmul']
        rw [hca₀, smul_zero, add_zero, add_nsmul] at h1
        exact h1.symm
      let Φ : ZMod c × A' →+ A :=
        { toFun := fun p ↦ p.1.val • a₀ + p.2.val
          map_zero' := by simp
          map_add' := fun p₁ p₂ ↦ by
            simp only [Prod.fst_add, Prod.snd_add, AddSubgroup.coe_add, hzmod_add]
            abel }
      have hΦ_bij : Function.Bijective Φ := by
        constructor
        · -- Injectivity via `hdvd`.
          intro p₁ p₂ hp
          have hsub : Φ (p₁ - p₂) = 0 := by rw [map_sub, hp, sub_self]
          rcases hdiff_eq : p₁ - p₂ with ⟨z, b⟩
          rw [hdiff_eq] at hsub
          rcases b.property with ⟨u, hu⟩
          let w : Fin (n + 1) → ℤ := (z.val : ℤ) • e₀ + tailEmb u
          have hgw : g₂ w = 0 := by
            calc g₂ w = (z.val : ℤ) • g₂ e₀ + g₂ (tailEmb u) := by
                  dsimp only [w]; rw [map_add, map_zsmul]
              _ = z.val • a₀ + b.val := by rw [natCast_zsmul]; exact congrArg (z.val • a₀ + ·) hu
              _ = 0 := hsub
          have hw0 : w 0 = (z.val : ℤ) := by
            change (z.val : ℤ) * e₀ 0 + tailEmb u 0 = (z.val : ℤ)
            simp [e₀, tailEmb]
          have hcdvd_int : (c : ℤ) ∣ (z.val : ℤ) := hw0 ▸ hdvd w hgw
          have hcdvd : c ∣ z.val := Int.ofNat_dvd.mp hcdvd_int
          have hzval : z.val = 0 := Nat.eq_zero_of_dvd_of_lt hcdvd z.val_lt
          have hz : z = 0 := (ZMod.val_eq_zero z).mp hzval
          have hb : b = 0 := Subtype.ext (by
            have hsub' : z.val • a₀ + b.val = 0 := hsub
            rw [hzval, zero_smul, zero_add] at hsub'
            exact hsub')
          have hdiff : p₁ - p₂ = 0 := hdiff_eq.trans (Prod.ext hz hb)
          exact sub_eq_zero.mp hdiff
        · -- Surjectivity.
          intro a
          rcases hg₂_surj a with ⟨w, rfl⟩
          have hw_decomp : w = w 0 • e₀ + tailEmb (Fin.tail w) := by
            funext j
            refine Fin.cases ?_ ?_ j
            · simp [e₀, tailEmb]
            · intro i; simp [e₀, tailEmb, Fin.tail]
          let z : ZMod c := (w 0 : ZMod c)
          have hdiff_dvd : (c : ℤ) ∣ (z.val : ℤ) - w 0 := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            push_cast
            simp [z]
          rcases hdiff_dvd with ⟨t, ht⟩
          have hsmul : (z.val : ℤ) • a₀ = w 0 • a₀ := by
            have h1 : (z.val : ℤ) = w 0 + (c : ℤ) * t := by linarith
            rw [h1, add_zsmul, mul_comm, mul_zsmul, natCast_zsmul, hca₀, smul_zero, add_zero]
          refine ⟨(z, ⟨g₂ (tailEmb (Fin.tail w)), ⟨Fin.tail w, rfl⟩⟩), ?_⟩
          calc z.val • a₀ + g₂ (tailEmb (Fin.tail w))
              = (z.val : ℤ) • a₀ + g₂ (tailEmb (Fin.tail w)) := by rw [natCast_zsmul]
            _ = w 0 • g₂ e₀ + g₂ (tailEmb (Fin.tail w)) := by rw [hsmul]
            _ = g₂ (w 0 • e₀ + tailEmb (Fin.tail w)) := by rw [map_add, map_zsmul]
            _ = g₂ w := by rw [← hw_decomp]
      let eSplit : A ≃+ ZMod c × A' := (AddEquiv.ofBijective Φ hΦ_bij).symm
      rcases ih (g₂.comp tailEmb).rangeRestrict hA'_surj with ⟨r, m, d, hd_pos, ⟨eA'⟩⟩
      let d' : Fin (m + 1) → ℕ := Fin.cons c d
      have hd'_pos : ∀ i : Fin (m + 1), 0 < d' i := Fin.cases hc_pos hd_pos
      let eRearr : ZMod c × ((Fin r → ℤ) × ((i : Fin m) → ZMod (d i))) ≃+
          (Fin r → ℤ) × ((i : Fin (m + 1)) → ZMod (d' i)) :=
        { toFun := fun p ↦ (p.2.1, fun i ↦ Fin.cases p.1 p.2.2 i)
          invFun := fun q ↦ (q.2 0, (q.1, fun i ↦ q.2 i.succ))
          left_inv := fun ⟨_, _, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i)
          map_add' := fun _ _ ↦ Prod.ext rfl (funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i) }
      exact ⟨r, m + 1, d', hd'_pos,
        ⟨eSplit.trans ((AddEquiv.prodCongr (AddEquiv.refl _) eA').trans eRearr)⟩⟩
    · -- `S` is empty, so `f` is injective, hence `A ≃+ (Fin (n + 1) → ℤ)`.
      have hf_inj : Function.Injective f := by
        intro v₁ v₂ hv
        have hker : f (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
        have hzero : v₁ - v₂ = 0 := by
          funext i
          by_contra hne
          exact hS ⟨((v₁ - v₂) i).natAbs, Int.natAbs_pos.mpr hne, f, hf, v₁ - v₂, i, hker, rfl⟩
        exact sub_eq_zero.mp hzero
      let e : A ≃+ (Fin (n + 1) → ℤ) := (AddEquiv.ofBijective f ⟨hf_inj, hf⟩).symm
      let eProd : (Fin (n + 1) → ℤ) ≃+
          (Fin (n + 1) → ℤ) × ((i : Fin 0) → ZMod (Fin.elim0 i)) :=
        { toFun := fun v ↦ (v, fun i ↦ Fin.elim0 i)
          invFun := Prod.fst
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun i ↦ Fin.elim0 i)
          map_add' := fun _ _ ↦ Prod.ext rfl (funext fun i ↦ Fin.elim0 i) }
      exact ⟨n + 1, 0, Fin.elim0, fun i ↦ Fin.elim0 i, ⟨e.trans eProd⟩⟩

/-- Explicit structure theorem for finitely generated commutative groups: every finitely generated
`CommGroup M` is isomorphic to
`(Fin r → Multiplicative ℤ) × Π i : Fin m, Multiplicative (ZMod (d i))`
with `0 < d i` for all `i`. -/
theorem fg_commGroup_equiv_free_prod_zmod (M : Type*) [CommGroup M] [Group.FG M] :
    ∃ (r m : ℕ) (d : Fin m → ℕ), (∀ i, 0 < d i) ∧
      Nonempty (M ≃* (Fin r → Multiplicative ℤ) × ((i : Fin m) → Multiplicative (ZMod (d i)))) := by
  classical
  rcases (Group.fg_iff (G := M)).mp ‹_› with ⟨S, hS, hSfin⟩
  let s : Finset M := hSfin.toFinset
  have hs : Subgroup.closure (s : Set M) = ⊤ := by simpa [s] using hS
  let gens : List M := s.toList
  let n : ℕ := gens.length
  let f : (Fin n → ℤ) →+ Additive M :=
    { toFun := fun v ↦ Additive.ofMul (∏ i : Fin n, (gens.get i) ^ (v i))
      map_zero' := by simp
      map_add' := fun v₁ v₂ ↦ by
        simp only [Pi.add_apply, zpow_add, Finset.prod_mul_distrib, ofMul_mul] }
  have hf_surj : Function.Surjective f := by
    let R : Subgroup M :=
      { carrier := { x | ∃ v : Fin n → ℤ, (∏ i : Fin n, (gens.get i) ^ (v i)) = x }
        mul_mem' := by
          rintro _ _ ⟨v₁, rfl⟩ ⟨v₂, rfl⟩
          exact ⟨v₁ + v₂, by simp [zpow_add, Finset.prod_mul_distrib]⟩
        one_mem' := ⟨0, by simp⟩
        inv_mem' := by
          rintro _ ⟨v, rfl⟩
          refine ⟨-v, ?_⟩
          simp [zpow_neg, Finset.prod_inv_distrib] }
    have hsR : ∀ x ∈ (s : Set M), x ∈ R := by
      intro x hx
      have hmem : x ∈ gens := Finset.mem_toList.mpr hx
      rcases List.get_of_mem hmem with ⟨i, rfl⟩
      refine ⟨Pi.single i 1, ?_⟩
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    intro a
    have hcl : Additive.toMul a ∈ Subgroup.closure (s : Set M) := hs.symm ▸ Subgroup.mem_top _
    have ha : Additive.toMul a ∈ R :=
      Subgroup.closure_induction hsR R.one_mem (fun _ _ _ _ h1 h2 ↦ R.mul_mem h1 h2)
        (fun _ _ h1 ↦ R.inv_mem h1) hcl
    rcases ha with ⟨v, hv⟩
    exact ⟨v, by simpa [f] using congrArg Additive.ofMul hv⟩
  rcases addCommGroup_surj_equiv_free_prod_zmod n f hf_surj with ⟨r, m, d, hd_pos, ⟨e⟩⟩
  refine ⟨r, m, d, hd_pos, ⟨?_⟩⟩
  exact
    { toFun := fun x ↦
        let p := e (Additive.ofMul x)
        (fun i ↦ Multiplicative.ofAdd (p.1 i), fun j ↦ Multiplicative.ofAdd (p.2 j))
      invFun := fun q ↦
        Additive.toMul (e.symm (fun i ↦ Multiplicative.toAdd (q.1 i),
          fun j ↦ Multiplicative.toAdd (q.2 j)))
      left_inv := fun x ↦ by
        change Additive.toMul (e.symm (e (Additive.ofMul x))) = x
        simp
      right_inv := fun ⟨q₁, q₂⟩ ↦ by
        have h1 : Additive.ofMul (Additive.toMul (e.symm
            (fun i ↦ Multiplicative.toAdd (q₁ i), fun j ↦ Multiplicative.toAdd (q₂ j)))) =
            e.symm (fun i ↦ Multiplicative.toAdd (q₁ i), fun j ↦ Multiplicative.toAdd (q₂ j)) :=
          ofMul_toMul _
        dsimp only
        rw [h1, e.apply_symm_apply]
        exact Prod.ext (funext fun i ↦ ofAdd_toAdd (q₁ i)) (funext fun j ↦ ofAdd_toAdd (q₂ j))
      map_mul' := fun x y ↦ by
        dsimp only
        rw [ofMul_mul, map_add]
        exact Prod.ext (funext fun i ↦ ofAdd_add _ _) (funext fun j ↦ ofAdd_add _ _) }

/-- **Theorem (`main.tex:423-426`)**: Every finitely generated abelian group is isomorphic to
the direct product of a finite family of cyclic groups. -/
theorem fg_commGroup_equiv_prod_cyclic.{u} (M : Type u) [CommGroup M] [Group.FG M] :
    ∃ (ι : Type) (_ : Fintype ι) (G : ι → Type u) (_ : ∀ i, CommGroup (G i)),
      (∀ i, IsCyclic (G i)) ∧ Nonempty (M ≃* ∀ i, G i) := by
  rcases fg_commGroup_equiv_free_prod_zmod M with ⟨r, m, d, hd_pos, ⟨φ⟩⟩
  let G : Fin r ⊕ Fin m → Type u := fun x ↦
    match x with
    | Sum.inl _ => ULift.{u} (Multiplicative ℤ)
    | Sum.inr i => ULift.{u} (Multiplicative (ZMod (d i)))
  let instG : ∀ x, CommGroup (G x) := fun x ↦
    match x with
    | Sum.inl _ => inferInstanceAs (CommGroup (ULift.{u} (Multiplicative ℤ)))
    | Sum.inr i => inferInstanceAs (CommGroup (ULift.{u} (Multiplicative (ZMod (d i)))))
  refine ⟨Fin r ⊕ Fin m, inferInstance, G, instG, ?_, ?_⟩
  · intro x
    cases x with
    | inl a =>
      have hcyc : IsCyclic (Multiplicative ℤ) :=
        ⟨⟨Multiplicative.ofAdd 1, fun z ↦ ⟨Multiplicative.toAdd z, by
          change Multiplicative.ofAdd (Multiplicative.toAdd z • (1 : ℤ)) = z
          simp⟩⟩⟩
      exact (MulEquiv.ulift (α := Multiplicative ℤ)).isCyclic.mpr hcyc
    | inr i =>
      have hcyc : IsCyclic (Multiplicative (ZMod (d i))) := by
        refine ⟨⟨Multiplicative.ofAdd 1, fun z ↦ ?_⟩⟩
        have : NeZero (d i) := ⟨Nat.ne_of_gt (hd_pos i)⟩
        refine ⟨(Multiplicative.toAdd z).val, ?_⟩
        change Multiplicative.ofAdd (((Multiplicative.toAdd z).val : ℤ) • (1 : ZMod (d i))) = z
        simp [zsmul_eq_mul]
      exact (MulEquiv.ulift (α := Multiplicative (ZMod (d i)))).isCyclic.mpr hcyc
  · refine ⟨φ.trans ?_⟩
    exact
      { toFun := fun pair x ↦
          match x with
          | Sum.inl a => ULift.up (pair.1 a)
          | Sum.inr i => ULift.up (pair.2 i)
        invFun := fun f ↦
          (fun a ↦ (f (Sum.inl a)).down, fun i ↦ (f (Sum.inr i)).down)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun f ↦ funext fun x ↦ by cases x <;> rfl
        map_mul' := fun x y ↦ funext fun s ↦ by cases s <;> rfl }

/-! ### Theorem (`main.tex:430-432`): Stiebe's trichotomy for EFA over abelian groups -/

/-- Folding a second monoid factor `H` into the state space of an EFA preserves the
accepted language. -/
theorem efa_fold_finite_factor {Q V M H : Type*} [Monoid M] [Monoid H]
    (A : EFA Q V (M × H)) :
    ∃ A' : EFA (Q × H) V M, A'.language = A.language := by
  classical
  let A' : EFA (Q × H) V M := {
    start := (A.start, 1)
    accept := { p | p.1 ∈ A.accept ∧ p.2 = 1 }
    trans := fun p a ↦ (A.trans p.1 a).image (fun t ↦ ((t.1, p.2 * t.2.2), t.2.1))
  }
  have hrun : ∀ {q₁ q₂ : Q} {h₁ h₂ : H} {w : List V} {m₁ m₂ : M},
      (∃ k, A'.Run ((q₁, h₁), w, m₁) ((q₂, h₂), [], m₂) k) ↔
      (∃ k, A.Run (q₁, w, (m₁, h₁)) (q₂, [], (m₂, h₂)) k) := by
    intro q₁ q₂ h₁ h₂ w m₁ m₂
    induction w generalizing q₁ h₁ m₁ with
    | nil =>
      constructor
      · rintro ⟨k, hr⟩
        cases hr with | refl => exact ⟨0, EFA.Run.refl _⟩
      · rintro ⟨k, hr⟩
        cases hr with | refl => exact ⟨0, EFA.Run.refl _⟩
    | cons a ws ih =>
      constructor
      · rintro ⟨k, hr⟩
        cases hr with
        | @reg _ p₁ _ _ _ _ _ htr hrest =>
          simp only [A', Finset.mem_image, Prod.mk.injEq] at htr
          rcases htr with ⟨⟨q', m', h'⟩, hmem, ⟨rfl, rfl⟩, rfl⟩
          rcases (ih (q₁ := q') (h₁ := h₁ * h') (m₁ := m₁)).mp ⟨k, hrest⟩ with ⟨k', hr'⟩
          by_cases h1 : ((1 : M), h') = 1
          · have hh' : h' = 1 := congrArg Prod.snd h1
            subst hh'; rw [mul_one] at hr'
            exact ⟨k', EFA.Run.reg hmem hr'⟩
          · exact ⟨k' + 1, EFA.Run.nonreg h1 hmem (by simpa [Prod.mk_mul_mk] using hr')⟩
        | @nonreg _ p₁ _ _ _ r _ k' hr1 htr hrest =>
          simp only [A', Finset.mem_image, Prod.mk.injEq] at htr
          rcases htr with ⟨⟨q', m', h'⟩, hmem, ⟨rfl, rfl⟩, rfl⟩
          rcases (ih (q₁ := q') (h₁ := h₁ * h') (m₁ := m₁ * m')).mp ⟨k', hrest⟩ with ⟨k'', hr'⟩
          have hne : (m', h') ≠ 1 := fun h1 ↦ hr1 (congrArg Prod.fst h1)
          exact ⟨k'' + 1, EFA.Run.nonreg hne hmem (by simpa [Prod.mk_mul_mk] using hr')⟩
      · rintro ⟨k, hr⟩
        cases hr with
        | @reg _ q' _ _ _ _ _ htr hrest =>
          rcases (ih (q₁ := q') (h₁ := h₁) (m₁ := m₁)).mpr ⟨k, hrest⟩ with ⟨k', hr'⟩
          have hmem : ((q', h₁ * 1), (1 : M)) ∈ A'.trans (q₁, h₁) a := by
            simp only [A', Finset.mem_image]
            exact ⟨(q', 1, 1), htr, rfl⟩
          rw [mul_one] at hmem
          exact ⟨k', EFA.Run.reg hmem hr'⟩
        | @nonreg _ q' _ _ _ r _ k' _ htr hrest =>
          rcases r with ⟨m', h'⟩
          rcases (ih (q₁ := q') (h₁ := h₁ * h') (m₁ := m₁ * m')).mpr
              ⟨k', by simpa [Prod.mk_mul_mk] using hrest⟩ with ⟨k'', hr'⟩
          have hmem : ((q', h₁ * h'), m') ∈ A'.trans (q₁, h₁) a := by
            simp only [A', Finset.mem_image]
            exact ⟨(q', m', h'), htr, rfl⟩
          by_cases hm1 : m' = 1
          · subst hm1; rw [mul_one] at hr'; exact ⟨k'', EFA.Run.reg hmem hr'⟩
          · exact ⟨k'' + 1, EFA.Run.nonreg hm1 hmem hr'⟩
  refine ⟨A', ?_⟩
  ext w
  rw [A'.mem_language_iff, A.mem_language_iff]
  constructor
  · rintro ⟨⟨f, hfH⟩, ⟨hf, rfl⟩, k, hr⟩
    exact ⟨f, hf, hrun.mp ⟨k, hr⟩⟩
  · rintro ⟨f, hf, k, hr⟩
    exact ⟨(f, 1), ⟨hf, rfl⟩, hrun.mpr ⟨k, hr⟩⟩

/-- Injective homomorphism `(Fin k → Multiplicative ℤ) →* ℚˣ` sending the `i`-th basis element
to the `i`-th prime number in `ℚˣ`. -/
noncomputable def mulFreeZToUnitsRat (k : ℕ) : (Fin k → Multiplicative ℤ) →* ℚˣ where
  toFun f := ∏ i : Fin k,
    (Units.mk0 (Nat.nth Nat.Prime i.val : ℚ)
      (Nat.cast_ne_zero.mpr (Nat.Prime.ne_zero
        (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i.val)))) ^
      Multiplicative.toAdd (f i)
  map_one' := by simp
  map_mul' f g := by
    simp only [Pi.mul_apply, toAdd_mul, zpow_add, Finset.prod_mul_distrib]

/-- `mulFreeZToUnitsRat k` is injective by unique prime factorization. -/
theorem mulFreeZToUnitsRat_injective (k : ℕ) :
    Function.Injective (mulFreeZToUnitsRat k) := by
  classical
  let p : Fin k → ℕ := fun i ↦ Nat.nth Nat.Prime i.val
  have hp : ∀ i : Fin k, Nat.Prime (p i) := fun i ↦
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i.val
  have hp_inj : Function.Injective p := fun i j h ↦
    Fin.ext (Nat.nth_injective Nat.infinite_setOfPred_prime h)
  have hker : ∀ f : Fin k → Multiplicative ℤ, mulFreeZToUnitsRat k f = 1 → f = 1 := by
    intro f hf
    let posExp : Fin k → ℕ := fun i ↦ (Multiplicative.toAdd (f i)).toNat
    let negExp : Fin k → ℕ := fun i ↦ (-Multiplicative.toAdd (f i)).toNat
    have hexp : ∀ i : Fin k, Multiplicative.toAdd (f i) = (posExp i : ℤ) - (negExp i : ℤ) := by
      intro i; dsimp [posExp, negExp]; omega
    have hq_eq : (∏ i : Fin k, (p i : ℚ) ^ (posExp i)) =
        (∏ i : Fin k, (p i : ℚ) ^ (negExp i)) := by
      have h1 : (∏ i : Fin k, (p i : ℚ) ^ (Multiplicative.toAdd (f i))) = 1 := by
        have hv := congrArg (Units.coeHom ℚ) hf
        rw [map_one] at hv
        simpa [mulFreeZToUnitsRat, p, map_prod, map_zpow] using hv
      have hprod : (∏ i : Fin k, (p i : ℚ) ^ (Multiplicative.toAdd (f i))) *
          (∏ i : Fin k, (p i : ℚ) ^ (negExp i)) =
          (∏ i : Fin k, (p i : ℚ) ^ (posExp i)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hpi : (p i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hp i).ne_zero
        rw [hexp i, ← zpow_natCast, ← zpow_add₀ hpi]
        simp
      rw [← hprod, h1, one_mul]
    have hnat : (∏ i : Fin k, p i ^ posExp i) = (∏ i : Fin k, p i ^ negExp i) :=
      Nat.cast_injective (R := ℚ) (by simpa [Nat.cast_prod, Nat.cast_pow] using hq_eq)
    funext i
    have hfact := congrArg (fun n : ℕ ↦ n.factorization (p i)) hnat
    have hne_pos : ∀ j ∈ (Finset.univ : Finset (Fin k)), p j ^ posExp j ≠ 0 :=
      fun j _ ↦ pow_ne_zero _ (hp j).ne_zero
    have hne_neg : ∀ j ∈ (Finset.univ : Finset (Fin k)), p j ^ negExp j ≠ 0 :=
      fun j _ ↦ pow_ne_zero _ (hp j).ne_zero
    rw [Nat.factorization_prod_apply hne_pos, Nat.factorization_prod_apply hne_neg] at hfact
    have hsum : ∀ e : Fin k → ℕ,
        (∑ j : Fin k, (p j ^ e j).factorization (p i)) = e i := by
      intro e
      rw [Finset.sum_eq_single i]
      · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          (hp i).factorization_self, mul_one]
      · intro j _ hji
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
        have hzero_f : (p j).factorization (p i) = 0 := by
          apply Nat.factorization_eq_zero_of_not_dvd
          intro hdvd
          exact hji (hp_inj ((Nat.prime_dvd_prime_iff_eq (hp i) (hp j)).mp hdvd).symm)
        rw [hzero_f, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum posExp, hsum negExp] at hfact
    have hzero : Multiplicative.toAdd (f i) = 0 := by rw [hexp i, hfact, sub_self]
    exact Multiplicative.toAdd.injective (by simpa using hzero)
  intro f g hfg
  have h1 : mulFreeZToUnitsRat k (f * g⁻¹) = 1 := by
    rw [map_mul, map_inv, hfg, mul_inv_cancel]
  exact eq_of_mul_inv_eq_one (hker _ h1)

/-- Any regular language is accepted by a finite-state EFA over any monoid `M`. -/
theorem acceptedByEFA_of_isRegular {V M : Type*} [Monoid M] {L : Language V}
    (hL : L.IsRegular) : AcceptedByEFA M L := by
  rcases hL with ⟨σ, hfin, D, rfl⟩
  let A : EFA σ V M := {
    start := D.start
    accept := D.accept
    trans := fun q a ↦ {(D.step q a, 1)}
  }
  have hrun : ∀ (q f : σ) (w : List V) (m₁ m₂ : M),
      (∃ k, A.Run (q, w, m₁) (f, [], m₂) k) ↔ D.evalFrom q w = f ∧ m₁ = m₂ := by
    intro q f w m₁ m₂
    induction w generalizing q with
    | nil =>
      constructor
      · rintro ⟨k, hr⟩; cases hr with | refl => exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, rfl⟩; exact ⟨0, EFA.Run.refl _⟩
    | cons a ws ih =>
      constructor
      · rintro ⟨k, hr⟩
        cases hr with
        | @reg _ q₁ _ _ _ _ _ htr hrest =>
          simp only [A, Finset.mem_singleton, Prod.mk.injEq] at htr
          rcases htr with ⟨rfl, _⟩
          rw [DFA.evalFrom_cons]
          exact (ih (D.step q a)).mp ⟨k, hrest⟩
        | @nonreg _ _ _ _ _ r _ _ hr1 htr _ =>
          simp only [A, Finset.mem_singleton, Prod.mk.injEq] at htr
          exact absurd htr.2 hr1
      · rintro ⟨heval, rfl⟩
        rw [DFA.evalFrom_cons] at heval
        rcases (ih (D.step q a)).mpr ⟨heval, rfl⟩ with ⟨k, hr⟩
        exact ⟨k, EFA.Run.reg (Finset.mem_singleton_self _) hr⟩
  rw [mem_acceptedByEFA_iff]
  refine ⟨σ, Finite.of_fintype σ, A, ?_⟩
  ext w
  rw [A.mem_language_iff, DFA.mem_accepts, DFA.eval]
  constructor
  · rintro ⟨f, hf, k, hr⟩
    exact ((hrun D.start f w 1 1).mp ⟨k, hr⟩).1 ▸ hf
  · intro hacc
    rcases (hrun D.start (D.evalFrom D.start w) w 1 1).mpr ⟨rfl, rfl⟩ with ⟨k, hr⟩
    exact ⟨D.evalFrom D.start w, hacc, k, hr⟩

private lemma acceptedByEFA_map_inj {V G₁ G₂ : Type*} [Monoid G₁] [Monoid G₂]
    (φ : G₁ →* G₂) (hφ : Function.Injective φ) {L : Language V}
    (hL : AcceptedByEFA G₁ L) : AcceptedByEFA G₂ L := by
  rw [mem_acceptedByEFA_iff] at hL ⊢
  rcases hL with ⟨Q, hQ, A, rfl⟩
  exact ⟨Q, hQ, A.mapMonoid φ, A.mapMonoid_language φ hφ⟩

/-- Helper: every finite-state EFA over a `CommGroup M` factors through a finitely generated
subgroup `H ≃* (Fin r → Multiplicative ℤ) × T`, with `r` embedded into `M`. -/
private lemma efa_commGroup_reduce {Q V M : Type*} [CommGroup M] [Finite Q] [Finite V]
    (A : EFA Q V M) :
    ∃ r : ℕ, (∃ ψ : (Fin r → Multiplicative ℤ) →* M, Function.Injective ψ) ∧
      AcceptedByEFA (Fin r → Multiplicative ℤ) A.language := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Fintype V := Fintype.ofFinite V
  let H : Subgroup M := Subgroup.closure (A.transitionElements : Set M)
  have : Group.FG H :=
    (Subgroup.fg_iff H).mpr ⟨A.transitionElements, rfl, A.transitionElements.finite_toSet⟩
  let AH : EFA Q V H := {
    start := A.start
    accept := A.accept
    trans := fun q a ↦ (A.trans q a).attach.image fun p ↦
      (p.1.1, ⟨p.1.2, Subgroup.subset_closure (A.mem_transitionElements p.2)⟩)
  }
  have hAH_lang : AH.language = A.language := by
    have hmap := AH.mapMonoid_language H.subtype Subtype.val_injective
    have heq : AH.mapMonoid H.subtype = A := by
      ext q a p
      · exact AH.mapMonoid_start H.subtype
      · exact Iff.of_eq (congrFun (congrArg Membership.mem (AH.mapMonoid_accept H.subtype)) q)
      · rw [AH.mem_mapMonoid_trans H.subtype]
        simp only [AH, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
          Subgroup.coe_subtype]
        constructor
        · rintro ⟨r₁, hr₁, ⟨⟨s', r'⟩, hmem, heq'⟩, rfl⟩
          rcases Prod.mk.inj heq' with ⟨hs, hr'⟩
          have hr_val : r' = p.2 := congrArg Subtype.val hr'
          rcases p with ⟨p1, p2⟩
          dsimp only at hs hr_val
          subst hs; subst hr_val
          exact hmem
        · intro hmem
          rcases p with ⟨p1, p2⟩
          exact ⟨p2, Subgroup.subset_closure (A.mem_transitionElements hmem),
            ⟨(p1, p2), hmem, rfl⟩, rfl⟩
    rw [← hmap, heq]
  rcases fg_commGroup_equiv_free_prod_zmod H with ⟨r, m, d, hd_pos, ⟨φ⟩⟩
  have : ∀ i : Fin m, NeZero (d i) := fun i ↦ ⟨Nat.ne_of_gt (hd_pos i)⟩
  let T := (i : Fin m) → Multiplicative (ZMod (d i))
  let _ : ∀ i : Fin m, Fintype (Multiplicative (ZMod (d i))) :=
    fun i ↦ Fintype.ofEquiv (ZMod (d i)) Multiplicative.ofAdd
  have : Finite T := inferInstance
  let ψ : (Fin r → Multiplicative ℤ) →* M :=
    H.subtype.comp (φ.symm.toMonoidHom.comp (MonoidHom.inl (Fin r → Multiplicative ℤ) T))
  have hψ_inj : Function.Injective ψ :=
    Subtype.val_injective.comp (φ.symm.injective.comp fun x y h ↦ by
      simpa using congrArg Prod.fst h)
  let Aprod := AH.mapMonoid φ.toMonoidHom
  have hAprod_lang : Aprod.language = A.language := by
    rw [AH.mapMonoid_language φ.toMonoidHom φ.injective, hAH_lang]
  rcases efa_fold_finite_factor Aprod with ⟨Afree, hAfree⟩
  refine ⟨r, ⟨ψ, hψ_inj⟩, ?_⟩
  rw [← hAprod_lang, ← hAfree]
  exact acceptedByEFA_of_efa Afree

/-- **Theorem (`main.tex:430-432`, class-level Stiebe Theorem 7)**: For every abelian group `M`,
the class of languages over a finite alphabet `V` accepted by EFAs over `M` is either
(1) the regular languages, (2) the languages accepted by EFAs over `ℤ^k` for some `k ≥ 1`, or
(3) the languages accepted by EFAs over `ℚˣ`. -/
theorem efa_abelian_family_trichotomy {V M : Type*} [CommGroup M] [Finite V] :
    { L : Language V | AcceptedByEFA M L } = { L : Language V | L.IsRegular } ∨
    (∃ k ≥ 1, { L : Language V | AcceptedByEFA M L } =
      { L : Language V | AcceptedByEFA (Fin k → Multiplicative ℤ) L }) ∨
    { L : Language V | AcceptedByEFA M L } = { L : Language V | AcceptedByEFA ℚˣ L } := by
  classical
  let HasRank : ℕ → Prop := fun k ↦
    ∃ ψ : (Fin k → Multiplicative ℤ) →* M, Function.Injective ψ
  have hmono : ∀ {a b : ℕ}, a ≤ b → HasRank b → HasRank a := by
    rintro a b hab ⟨ψ, hψ⟩
    let emb : (Fin a → Multiplicative ℤ) →* (Fin b → Multiplicative ℤ) :=
      { toFun := fun f i ↦ if h : i.val < a then f ⟨i.val, h⟩ else 1
        map_one' := funext fun i ↦ by by_cases h : i.val < a <;> simp [h]
        map_mul' := fun f g ↦ funext fun i ↦ by by_cases h : i.val < a <;> simp [h] }
    have hemb : Function.Injective emb := by
      intro f g h
      funext i
      have hi := congrFun h ⟨i.val, lt_of_lt_of_le i.isLt hab⟩
      simp only [emb, MonoidHom.coe_mk, OneHom.coe_mk, i.isLt, ↓reduceDIte] at hi
      exact hi
    exact ⟨ψ.comp emb, hψ.comp hemb⟩
  by_cases hinf : ∀ k, HasRank k
  · right; right
    ext L
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hL
      rw [mem_acceptedByEFA_iff] at hL
      rcases hL with ⟨Q, hQ, A, rfl⟩
      rcases efa_commGroup_reduce A with ⟨r, _, hr⟩
      exact acceptedByEFA_map_inj (mulFreeZToUnitsRat r) (mulFreeZToUnitsRat_injective r) hr
    · intro hL
      rw [mem_acceptedByEFA_iff] at hL
      rcases hL with ⟨Q, hQ, A, rfl⟩
      rcases efa_commGroup_reduce A with ⟨r, _, hr⟩
      rcases hinf r with ⟨ψ, hψ⟩
      exact acceptedByEFA_map_inj ψ hψ hr
  · push Not at hinf
    let m := Nat.find hinf
    have hm_not : ¬ HasRank m := Nat.find_spec hinf
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      apply hm_not
      rw [hm0]
      exact ⟨1, fun f g _ ↦ funext fun i ↦ Fin.elim0 i⟩
    by_cases hm1 : m = 1
    · left
      ext L
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro hL
        rw [mem_acceptedByEFA_iff] at hL
        rcases hL with ⟨Q, hQ, A, rfl⟩
        rcases efa_commGroup_reduce A with ⟨r, hr_rank, hr_acc⟩
        have hr0 : r = 0 := by
          by_contra hrne
          have : 1 ≤ r := Nat.pos_of_ne_zero hrne
          exact hm_not (hm1 ▸ hmono this hr_rank)
        subst hr0
        rw [mem_acceptedByEFA_iff] at hr_acc
        rcases hr_acc with ⟨Q', hQ', A', hA'⟩
        rw [← hA']
        exact isRegular_efa_of_fg_finite (fun H _ ↦ inferInstance) A'
      · exact acceptedByEFA_of_isRegular
    · right; left
      let k := m - 1
      have hk1 : 1 ≤ k := by omega
      have hk_rank : HasRank k := not_not.mp (Nat.find_min hinf (by omega))
      refine ⟨k, hk1, ?_⟩
      ext L
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro hL
        rw [mem_acceptedByEFA_iff] at hL
        rcases hL with ⟨Q, hQ, A, rfl⟩
        rcases efa_commGroup_reduce A with ⟨r, hr_rank, hr_acc⟩
        have hr_le : r ≤ k := by
          by_contra hgt
          exact hm_not (hmono (show m ≤ r by omega) hr_rank)
        let emb : (Fin r → Multiplicative ℤ) →* (Fin k → Multiplicative ℤ) :=
          { toFun := fun f i ↦ if h : i.val < r then f ⟨i.val, h⟩ else 1
            map_one' := funext fun i ↦ by by_cases h : i.val < r <;> simp [h]
            map_mul' := fun f g ↦ funext fun i ↦ by by_cases h : i.val < r <;> simp [h] }
        have hemb : Function.Injective emb := by
          intro f g h
          funext i
          have hi := congrFun h ⟨i.val, lt_of_lt_of_le i.isLt hr_le⟩
          simp only [emb, MonoidHom.coe_mk, OneHom.coe_mk, i.isLt, ↓reduceDIte] at hi
          exact hi
        exact acceptedByEFA_map_inj emb hemb hr_acc
      · intro hL
        rcases hk_rank with ⟨ψ, hψ⟩
        exact acceptedByEFA_map_inj ψ hψ hL

/-- **Theorem (`main.tex:430-432`)**: Every language accepted by an EFA over an abelian group is
regular, accepted by an EFA over `ℤ^k`, or accepted by an EFA over `ℚˣ`. -/
theorem efa_abelian_trichotomy {Q V M : Type*} [CommGroup M] [Finite Q] [Finite V]
    (A : EFA Q V M) :
    A.language.IsRegular ∨
    (∃ k ≥ 1, AcceptedByEFA (Fin k → Multiplicative ℤ) A.language) ∨
    AcceptedByEFA ℚˣ A.language := by
  have hmem : A.language ∈ { L : Language V | AcceptedByEFA M L } := acceptedByEFA_of_efa A
  rcases efa_abelian_family_trichotomy (V := V) (M := M) with h | ⟨k, hk, h⟩ | h
  · rw [h] at hmem; exact Or.inl hmem
  · rw [h] at hmem; exact Or.inr (Or.inl ⟨k, hk, hmem⟩)
  · rw [h] at hmem; exact Or.inr (Or.inr hmem)

/-! ### Theorem `omega` (`main.tex:489-492`): `{a^n b^n}` requires `Ω(n)` group memory -/

section OmegaEFA

variable {Q M : Type*} [Monoid M]

private lemma efa_run_split {A : EFA Q Bool M} {q₁ q₃ : Q} {u v : List Bool} {m₁ m₃ : M} {k : ℕ}
    (hr : A.Run (q₁, u ++ v, m₁) (q₃, [], m₃) k) :
    ∃ q₂ m₂ k₁ k₂, k = k₁ + k₂ ∧
      A.Run (q₁, u ++ v, m₁) (q₂, v, m₂) k₁ ∧ A.Run (q₂, v, m₂) (q₃, [], m₃) k₂ := by
  induction u generalizing q₁ m₁ k with
  | nil =>
    exact ⟨q₁, m₁, 0, k, (Nat.zero_add k).symm, EFA.Run.refl _, hr⟩
  | cons a us ih =>
    cases hr with
    | @reg _ s _ _ _ _ _ htr hrest =>
      rcases ih hrest with ⟨q₂, m₂, k₁, k₂, rfl, h1, h2⟩
      exact ⟨q₂, m₂, k₁, k₂, rfl, EFA.Run.reg htr h1, h2⟩
    | @nonreg _ s _ _ _ r _ k' hr1 htr hrest =>
      rcases ih hrest with ⟨q₂, m₂, k₁, k₂, rfl, h1, h2⟩
      exact ⟨q₂, m₂, k₁ + 1, k₂, by omega, EFA.Run.nonreg hr1 htr h1, h2⟩

private lemma efa_run_strip_suffix {A : EFA Q Bool M} {q₁ q₂ : Q} {u v : List Bool}
    {m₁ m₂ : M} {k : ℕ} (hr : A.Run (q₁, u ++ v, m₁) (q₂, v, m₂) k) :
    ∀ tail, A.Run (q₁, u ++ tail, m₁) (q₂, tail, m₂) k := by
  induction u generalizing q₁ m₁ k with
  | nil =>
    intro tail
    generalize hc₁ : (q₁, ([] : List Bool) ++ v, m₁) = c₁ at hr
    generalize hc₂ : (q₂, v, m₂) = c₂ at hr
    cases hr with
    | refl =>
      rw [← hc₁] at hc₂
      rcases Prod.mk.inj hc₂ with ⟨rfl, hc'⟩
      rcases Prod.mk.inj hc' with ⟨_, rfl⟩
      exact EFA.Run.refl _
    | @reg _ s a w _ _ _ _ hrest =>
      rcases Prod.mk.inj hc₁ with ⟨_, hc'⟩
      rcases Prod.mk.inj hc' with ⟨hw, _⟩
      subst hc₂
      have hlen := hrest.length_step
      simp only [List.nil_append] at hw
      rw [hw] at hlen
      simp only [List.length_cons] at hlen
      omega
    | @nonreg _ s a w _ _ _ _ _ _ hrest =>
      rcases Prod.mk.inj hc₁ with ⟨_, hc'⟩
      rcases Prod.mk.inj hc' with ⟨hw, _⟩
      subst hc₂
      have hlen := hrest.length_step
      simp only [List.nil_append] at hw
      rw [hw] at hlen
      simp only [List.length_cons] at hlen
      omega
  | cons a us ih =>
    intro tail
    generalize hc₁ : (q₁, (a :: us) ++ v, m₁) = c₁ at hr
    generalize hc₂ : (q₂, v, m₂) = c₂ at hr
    cases hr with
    | refl =>
      rw [← hc₁] at hc₂
      have hlen := congrArg List.length (Prod.mk.inj (Prod.mk.inj hc₂).2).1
      simp only [List.cons_append, List.length_cons, List.length_append] at hlen
      omega
    | @reg _ s a' w _ _ _ htr hrest =>
      rcases Prod.mk.inj hc₁ with ⟨rfl, hc'⟩
      rcases Prod.mk.inj hc' with ⟨hw, rfl⟩
      rcases List.cons.inj hw with ⟨rfl, rfl⟩
      subst hc₂
      exact EFA.Run.reg htr (ih hrest tail)
    | @nonreg _ s a' w _ r _ k' hr1 htr hrest =>
      rcases Prod.mk.inj hc₁ with ⟨rfl, hc'⟩
      rcases Prod.mk.inj hc' with ⟨hw, rfl⟩
      rcases List.cons.inj hw with ⟨rfl, rfl⟩
      subst hc₂
      exact EFA.Run.nonreg hr1 htr (ih hrest tail)

private lemma efa_run_append_suffix {A : EFA Q Bool M} {q₁ q₂ : Q} {u : List Bool}
    {m₁ m₂ : M} {k : ℕ} (hr : A.Run (q₁, u, m₁) (q₂, [], m₂) k) (tail : List Bool) :
    A.Run (q₁, u ++ tail, m₁) (q₂, tail, m₂) k :=
  efa_run_strip_suffix (u := u) (v := []) (by simpa using hr) tail

private lemma efa_run_zero_pump [Fintype Q] {A : EFA Q Bool M} {q₁ q₂ : Q} {s : ℕ}
    {m₁ m₂ : M} (hs : Fintype.card Q < s)
    (hr : A.Run (q₁, List.replicate s false, m₁) (q₂, [], m₂) 0) :
    ∃ p > 0, A.Run (q₁, List.replicate (s + p) false, m₁) (q₂, [], m₂) 0 := by
  have hex_seq : ∀ {q₀ : Q} {n : ℕ} {m : M},
      A.Run (q₀, List.replicate n false, m) (q₂, [], m₂) 0 →
      m = m₂ ∧ ∃ st : Fin (n + 1) → Q, st 0 = q₀ ∧ st ⟨n, Nat.lt_succ_self _⟩ = q₂ ∧
        ∀ i : Fin n, (st i.succ, (1 : M)) ∈ A.trans (st i.castSucc) false := by
    intro q₀ n
    induction n generalizing q₀ with
    | zero =>
      intro m hrun
      cases hrun with
      | refl => exact ⟨rfl, fun _ ↦ q₂, rfl, rfl, fun i ↦ Fin.elim0 i⟩
    | succ n ih =>
      intro m hrun
      cases hrun with
      | @reg _ s₁ _ _ _ _ _ htr hrest =>
        rcases ih hrest with ⟨hm, st, h0, hend, hstep⟩
        refine ⟨hm, Fin.cons q₀ st, rfl, hend, fun i ↦ Fin.cases ?_ (fun j ↦ hstep j) i⟩
        simpa [h0] using htr
  have hbuild : ∀ {qa qb : Q} {n : ℕ} {m : M} (st : Fin (n + 1) → Q),
      st 0 = qa → st ⟨n, Nat.lt_succ_self _⟩ = qb →
      (∀ i : Fin n, (st i.succ, (1 : M)) ∈ A.trans (st i.castSucc) false) →
      ∀ tail, A.Run (qa, List.replicate n false ++ tail, m) (qb, tail, m) 0 := by
    intro qa qb n
    induction n generalizing qa with
    | zero =>
      intro m st h0 hend _ tail
      have : qa = qb := h0.symm.trans hend
      subst this; exact EFA.Run.refl _
    | succ n ih =>
      intro m st h0 hend hstep tail
      have h1 : (st (1 : Fin (n + 2)), (1 : M)) ∈ A.trans qa false := by
        simpa [h0] using hstep 0
      exact EFA.Run.reg h1 (ih (fun i ↦ st i.succ) rfl hend (fun i ↦ hstep i.succ) tail)
  rcases hex_seq hr with ⟨hm, st, h0, hend, hstep⟩
  subst hm
  have hcard : Fintype.card Q < Fintype.card (Fin (s + 1)) := by
    simp only [Fintype.card_fin]; omega
  rcases Fintype.exists_ne_map_eq_of_card_lt st hcard with ⟨i, j, hij, hst_eq⟩
  wlog hlt : i.val < j.val generalizing i j
  · exact this j i hij.symm hst_eq.symm
      (lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Fin.val_ne_of_ne hij.symm))
  let p := j.val - i.val
  have hp : 0 < p := by omega
  have hseg : ∀ (a b : ℕ) (hab : a ≤ b) (hb : b ≤ s) (tail : List Bool),
      A.Run (st ⟨a, by omega⟩, List.replicate (b - a) false ++ tail, m₁)
        (st ⟨b, by omega⟩, tail, m₁) 0 := by
    intro a b hab hb tail
    refine hbuild (fun t : Fin (b - a + 1) ↦ st ⟨a + t.val, by omega⟩)
      rfl (congrArg st (Fin.ext (by dsimp; omega))) (fun t ↦ ?_) tail
    have ht := hstep ⟨a + t.val, by omega⟩
    have h1 : (⟨a + t.val, by omega⟩ : Fin s).castSucc = ⟨a + t.val, by omega⟩ := rfl
    have h2 : (⟨a + t.val, by omega⟩ : Fin s).succ = ⟨a + (t.val + 1), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    simpa [h1, h2] using ht
  have r1 := hseg 0 i.val (Nat.zero_le _) (by omega) (List.replicate (p + (s - i.val)) false)
  have r2 := hseg i.val j.val (le_of_lt hlt) (by omega) (List.replicate (s - i.val) false)
  have r3 := hseg i.val s (by omega) le_rfl []
  have hsum : i.val + (p + (s - i.val)) = s + p := by omega
  have hcomb := (r1.trans (by
    rw [show p + (s - i.val) = (j.val - i.val) + (s - i.val) from rfl, List.replicate_add]
    exact r2)).trans (by
      have heq : st ⟨j.val, by omega⟩ = st ⟨i.val, by omega⟩ := hst_eq.symm
      rw [heq, ← List.append_nil (List.replicate (s - i.val) false)]
      exact r3)
  refine ⟨p, hp, ?_⟩
  rw [show st ⟨0, by omega⟩ = q₁ from h0, show st ⟨s, by omega⟩ = q₂ from hend,
    Nat.sub_zero, ← List.replicate_add, hsum] at hcomb
  simpa using hcomb

private lemma efa_run_pump_false_block [Fintype Q] {A : EFA Q Bool M} :
    ∀ {k n : ℕ} {q₁ q₂ : Q} {m₁ m₂ : M},
      (k + 1) * (Fintype.card Q + 1) ≤ n →
      A.Run (q₁, List.replicate n false, m₁) (q₂, [], m₂) k →
      ∃ p > 0, A.Run (q₁, List.replicate (n + p) false, m₁) (q₂, [], m₂) k := by
  intro k
  induction k with
  | zero =>
    intro n q₁ q₂ m₁ m₂ hn hr
    exact efa_run_zero_pump (by omega) hr
  | succ k ih =>
    intro n q₁ q₂ m₁ m₂ hn hr
    have hfind : ∀ {t : ℕ} {qa : Q} {ma : M},
        A.Run (qa, List.replicate t false, ma) (q₂, [], m₂) (k + 1) →
        ∃ (t₁ t₂ : ℕ) (qb qc : Q) (r : M),
          t = t₁ + 1 + t₂ ∧ r ≠ 1 ∧ (qc, r) ∈ A.trans qb false ∧
          A.Run (qa, List.replicate t₁ false, ma) (qb, [], ma) 0 ∧
          A.Run (qc, List.replicate t₂ false, ma * r) (q₂, [], m₂) k := by
      intro t
      induction t with
      | zero => intro qa ma h; cases h
      | succ t' ih_t =>
        intro qa ma h
        cases h with
        | @reg _ s _ _ _ _ _ htr hrest =>
          rcases ih_t hrest with ⟨t₁, t₂, qb, qc, r, ht, hr1, htr', h1, h2⟩
          refine ⟨t₁ + 1, t₂, qb, qc, r, by omega, hr1, htr', ?_, h2⟩
          exact EFA.Run.reg htr h1
        | @nonreg _ s _ _ _ r _ _ hr1 htr hrest =>
          exact ⟨0, t', qa, s, r, by omega, hr1, htr, EFA.Run.refl _, hrest⟩
    rcases hfind hr with ⟨t₁, t₂, qb, qc, r, ht, hr1, htr, hpre, hsuf⟩
    by_cases ht1 : Fintype.card Q < t₁
    · rcases efa_run_zero_pump ht1 hpre with ⟨p, hp, hpre'⟩
      refine ⟨p, hp, ?_⟩
      have h1 := efa_run_append_suffix hpre' (false :: List.replicate t₂ false)
      have h2 := EFA.Run.nonreg hr1 htr hsuf
      have hcomb := h1.trans h2
      have hrep : List.replicate (t₁ + p) false ++ false :: List.replicate t₂ false =
          List.replicate (n + p) false := by
        rw [show false :: List.replicate t₂ false = List.replicate (t₂ + 1) false from rfl,
          ← List.replicate_add]
        congr 1; omega
      rw [hrep] at hcomb
      simpa using hcomb
    · have ht2 : (k + 1) * (Fintype.card Q + 1) ≤ t₂ := by nlinarith
      rcases ih ht2 hsuf with ⟨p, hp, hsuf'⟩
      refine ⟨p, hp, ?_⟩
      have h1 := efa_run_append_suffix hpre (false :: List.replicate (t₂ + p) false)
      have h2 := EFA.Run.nonreg hr1 htr hsuf'
      have hcomb := h1.trans h2
      have hrep : List.replicate t₁ false ++ false :: List.replicate (t₂ + p) false =
          List.replicate (n + p) false := by
        rw [show false :: List.replicate (t₂ + p) false =
            List.replicate (t₂ + p + 1) false from rfl,
          ← List.replicate_add]
        congr 1; omega
      rw [hrep] at hcomb
      simpa using hcomb

/-- **Theorem `omega` (`main.tex:489-492`)**: If a finite-state EFA `A` over a group `M`
accepts `{a^n b^n | n ≥ 1}`, then `gmc_A(n) ∈ Ω(n)`. -/
theorem efa_anbn_gmc_bigOmega [Finite Q] (A : EFA Q Bool M)
    (hL : A.language = langAnBn) :
    IsBigOmega A.gmc id := by
  let _ : Fintype Q := Fintype.ofFinite Q
  rw [isBigOmega_iff]
  refine ⟨4 * (Fintype.card Q + 1), by positivity, fun N ↦ ?_⟩
  let m := max N (2 * (Fintype.card Q + 1))
  have hm_ge : 2 * (Fintype.card Q + 1) ≤ m := le_max_right _ _
  have hm_N : N ≤ m := le_max_left _ _
  have hm1 : 1 ≤ m := by omega
  refine ⟨2 * m, by omega, Nat.mul_pos (by decide) hm1, ?_⟩
  let w : List Bool := List.replicate m false ++ List.replicate m true
  have hw_len : w.length = 2 * m := by simp [w]; omega
  have hw_mem : w ∈ A.language := by rw [hL, mem_langAnBn_iff]; exact ⟨m, hm1, rfl⟩
  rcases A.exists_run_gmcWord hw_mem with ⟨f, hf, hr⟩
  rcases efa_run_split hr with ⟨q₂, m₂, k₁, k₂, hk_eq, hr₁, hr₂⟩
  have hlt : m < (k₁ + 1) * (Fintype.card Q + 1) := by
    by_contra hge
    have hr₁_clean : A.Run (A.start, List.replicate m false, 1) (q₂, [], m₂) k₁ := by
      simpa using efa_run_strip_suffix hr₁ []
    rcases efa_run_pump_false_block (Nat.le_of_not_lt hge) hr₁_clean with ⟨p, hp, hr₁'⟩
    have hfull := (efa_run_append_suffix hr₁' (List.replicate m true)).trans hr₂
    have hmem' : List.replicate (m + p) false ++ List.replicate m true ∈ langAnBn := by
      rw [← hL, A.mem_language_iff]
      exact ⟨f, hf, k₁ + k₂, hfull⟩
    rw [mem_langAnBn_iff] at hmem'
    rcases hmem' with ⟨n', _, heq⟩
    have hcntf := congrArg (List.count false) heq
    have hcntt := congrArg (List.count true) heq
    simp only [List.count_append, List.count_replicate, beq_iff_eq, Bool.false_eq_true,
      Bool.true_eq_false, ↓reduceIte, Nat.add_zero, Nat.zero_add] at hcntf hcntt
    omega
  have hjc_le : A.gmcWord w ≤ A.gmc (2 * m) := by
    rw [← hw_len]; exact A.gmcWord_le_gmc w
  dsimp only [id]
  nlinarith

end OmegaEFA

end Papers.arxiv_2309_02749
