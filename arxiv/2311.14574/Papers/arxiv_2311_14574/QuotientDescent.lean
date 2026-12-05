module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Bonatto, "Two Galois connections for
   left quasigroups", arXiv:2311.14574, https://arxiv.org/abs/2311.14574. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_14574.GaloisConnections

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Quotient Descent, Non-Congruence Cayley Kernels, and Simple Examples

Formalization of the remaining compiled claims in Sections 1.2–1.3 and Section 2 of Marco
Bonatto's *Two Galois connections for left quasigroups* (`arXiv:2311.14574`, `Galois_3.tex`):

- `Galois_3.tex:276, 347`: `cayleySetoid N` and `cayleyKernel Q` need not be congruences
  (`NonFaithfulSimple3.not_isCayley`, `exists_admissible_not_con_cayleySetoid`).
- `Galois_3.tex:541`: sharp quotient descent for surjectivity of `disUpperCon` together with
  counterexample `CE18` refuting unconditional quotient descent (`refuted_disUpperCon_onto_quot`).
- `Galois_3.tex:560, 678`: failure of CDOs on `ProjTwo` and simplicity, `cayleyKernel = ⊤`,
  `¬ HasCDOs`, and `¬ HasCDSg` for `AffineLQ (ZMod p) 0 (AddEquiv.refl _) 1` (`p` prime).
- `Galois_3.tex:636`: quotient descent of injectivity of `cayleySetoid`, impossibility of
  surjectivity onto `Setoid Q` when `|Q| ≥ 3`, disproof of quotient descent for `onto Con`
  (`refuted_cayleySetoid_onto_con_quot`), and sharp repair under `disRelCon α = disUpperCon α`.
-/

public section

namespace Papers.arxiv_2311_14574

open FirstOrder.Language

/-! ### Non-Congruence `cayleySetoid` and `cayleyKernel` (`Galois_3.tex:276, 347`) -/

section NonCayleyExamples

/-- `NonFaithfulSimple3` is not a Cayley left quasigroup (`Galois_3.tex:347`): its Cayley
kernel equates `⟨0⟩` and `⟨1⟩`, yet `⟨2⟩ * ⟨0⟩ = ⟨0⟩` and `⟨2⟩ * ⟨1⟩ = ⟨2⟩` have distinct
left translations. -/
theorem NonFaithfulSimple3.not_isCayley : ¬ IsCayley NonFaithfulSimple3 := by
  rintro ⟨α, hα⟩
  have h01 : α ⟨0⟩ ⟨1⟩ := by
    change α.toSetoid ⟨0⟩ ⟨1⟩; rw [hα]
    exact cayleyKernel_rel_iff_forall.mpr fun ⟨z⟩ ↦ by fin_cases z <;> rfl
  have h02 : α ⟨0⟩ ⟨2⟩ := by
    simpa only [show (⟨2⟩ : NonFaithfulSimple3) * ⟨0⟩ = ⟨0⟩ from rfl,
      show (⟨2⟩ : NonFaithfulSimple3) * ⟨1⟩ = ⟨2⟩ from rfl] using α.mul_equiv (α.refl ⟨2⟩) h01
  have hcay02 : cayleyKernel NonFaithfulSimple3 ⟨0⟩ ⟨2⟩ := by
    change α.toSetoid ⟨0⟩ ⟨2⟩ at h02; rwa [hα] at h02
  have hmul := cayleyKernel_rel_iff_forall.mp hcay02 ⟨0⟩
  exact absurd (congrArg NonFaithfulSimple3.val hmul) (by decide)

theorem NonFaithfulSimple3.cayleySetoid_bot_not_con :
    ¬ ∃ α : Con NonFaithfulSimple3,
        α.toSetoid = cayleySetoid (⊥ : Admissible NonFaithfulSimple3).toSubgroup :=
  NonFaithfulSimple3.not_isCayley

/-- Counterexample showing that for $N \in \mathcal{N}'(Q)$, $\mathrm{con}_N$ need not be a
congruence (`Galois_3.tex:276`), and $\lambda_Q$ need not be a congruence (`Galois_3.tex:347`). -/
theorem exists_admissible_not_con_cayleySetoid :
    ∃ (Q : Type) (_ : LeftQuasigroup Q) (N : Admissible Q),
      ¬ ∃ α : Con Q, α.toSetoid = cayleySetoid N.toSubgroup :=
  ⟨NonFaithfulSimple3, inferInstance, ⊥, NonFaithfulSimple3.cayleySetoid_bot_not_con⟩

end NonCayleyExamples

/-! ### Properties of Simple Examples in Ex 2.3(i) and Ex 2.6(i) (`Galois_3.tex:560, 678`) -/

section SimpleClassificationComplements

theorem projTwo_not_hasCDOs : ¬ HasCDOs ProjTwo := fun h ↦ by
  have hc : IsConnectedBy ProjTwo (dis ProjTwo) := h.isConnectedBy_dis
  obtain ⟨g, _, h01⟩ := (isConnectedBy_iff.mp hc) ⟨0⟩ ⟨1⟩
  have hfix : ∀ k : lmlt ProjTwo, k.1 ⟨1⟩ = ⟨1⟩ := fun k ↦ by
    induction k using lmlt_induction with
    | hgen _ => rfl
    | hone => rfl
    | hmul a b iha ihb => simp only [Subgroup.coe_mul, Equiv.Perm.mul_apply, ihb, iha]
    | hinv a iha =>
      have heq := congrArg a⁻¹.1 iha
      rw [← Equiv.Perm.mul_apply, ← Subgroup.coe_mul, inv_mul_cancel] at heq
      exact heq.symm
  rw [hfix g] at h01
  exact absurd (congrArg ProjTwo.val h01) (by decide)

namespace AffineLQ

/-- On `AffineLQ (ZMod p) 0 (AddEquiv.refl (ZMod p)) 1`, all left translations equal `(+ 1)`,
so the Cayley kernel is `⊤` (`Galois_3.tex:560`). -/
theorem constOne_cayleyKernel_eq_top (p : ℕ) :
    cayleyKernel (AffineLQ (ZMod p) 0 (AddEquiv.refl (ZMod p)) 1) = ⊤ := by
  ext x y
  simp only [Setoid.top_def, cayleyKernel_rel_iff_forall]
  exact ⟨fun _ ↦ trivial, fun _ _ ↦ rfl⟩

/-- For a prime `p`, `AffineLQ (ZMod p) 0 (AddEquiv.refl (ZMod p)) 1` is simple
(`Galois_3.tex:560`). -/
theorem constOne_isSimple_of_prime {p : ℕ} (hp : Nat.Prime p) :
    IsSimple (AffineLQ (ZMod p) 0 (AddEquiv.refl (ZMod p)) 1) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have h01_val : (0 : ZMod p) ≠ 1 := fun h ↦
    hp.ne_one (ZMod.one_eq_zero_iff.mp h.symm)
  refine ⟨⟨⟨0⟩, ⟨1⟩, fun h ↦ h01_val (congrArg AffineLQ.val h)⟩, fun α ↦ ?_⟩
  by_cases hbot : α = ⊥
  · exact Or.inl hbot
  · right
    have hne : ∃ a b : ZMod p, α ⟨a⟩ ⟨b⟩ ∧ a ≠ b := by
      by_contra hall
      push Not at hall
      apply hbot
      ext ⟨a⟩ ⟨b⟩
      rw [Congruence.bot_rel]
      exact ⟨fun h ↦ by ext; exact hall a b h, fun h ↦ h ▸ α.refl _⟩
    obtain ⟨a, b, hab, hneq⟩ := hne
    have hshift : ∀ (n : ℕ) (u v : ZMod p),
        α ⟨u⟩ ⟨v⟩ → α ⟨u + n⟩ ⟨v + n⟩ := fun n u v huv ↦ by
      induction n with
      | zero => simpa using huv
      | succ n ih =>
        have hm := α.mul_equiv (α.refl (⟨0⟩ : AffineLQ (ZMod p) 0 (AddEquiv.refl _) 1)) ih
        have h0u : (⟨0⟩ : AffineLQ (ZMod p) 0 (AddEquiv.refl (ZMod p)) 1) * ⟨u + n⟩ =
            ⟨u + (n + 1 : ℕ)⟩ := by
          ext; change (0 : ZMod p) + (u + ↑n) + 1 = u + ↑(n + 1)
          simp only [zero_add, Nat.cast_add, Nat.cast_one, add_assoc]
        have h0v : (⟨0⟩ : AffineLQ (ZMod p) 0 (AddEquiv.refl (ZMod p)) 1) * ⟨v + n⟩ =
            ⟨v + (n + 1 : ℕ)⟩ := by
          ext; change (0 : ZMod p) + (v + ↑n) + 1 = v + ↑(n + 1)
          simp only [zero_add, Nat.cast_add, Nat.cast_one, add_assoc]
        rwa [h0u, h0v] at hm
    let d : ZMod p := b - a
    have hd0 : d ≠ 0 := sub_ne_zero.mpr hneq.symm
    have h0d : α ⟨0⟩ ⟨d⟩ := by
      have h := hshift (-a).val a b hab
      simpa [d, ZMod.natCast_zmod_val, add_neg_cancel, sub_eq_add_neg, add_comm] using h
    have hstep : ∀ k : ℕ, α ⟨0⟩ ⟨(k : ZMod p) * d⟩ := fun k ↦ by
      induction k with
      | zero => simpa using α.refl ⟨0⟩
      | succ k ih =>
        have h := hshift ((k : ZMod p) * d).val 0 d h0d
        simp only [ZMod.natCast_zmod_val, zero_add] at h
        refine α.trans ih ?_
        simpa [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm] using h
    have hcop : Nat.Coprime d.val p := (hp.coprime_iff_not_dvd.mpr fun hdvd ↦
      hd0 ((ZMod.natCast_zmod_val d).symm.trans ((ZMod.natCast_eq_zero_iff d.val p).mpr hdvd))).symm
    have hmul_inv : d⁻¹ * d = 1 := by
      rw [mul_comm, ZMod.mul_inv_eq_gcd, hcop.gcd_eq_one, Nat.cast_one]
    have hall0 : ∀ x : ZMod p, α ⟨0⟩ ⟨x⟩ := fun x ↦ by
      have h := hstep (x * d⁻¹).val
      rwa [ZMod.natCast_zmod_val, mul_assoc, hmul_inv, mul_one] at h
    ext ⟨x⟩ ⟨y⟩
    simp only [Congruence.top_rel, iff_true]
    exact α.trans (α.symm (hall0 x)) (hall0 y)

theorem constOne_not_hasCDOs {p : ℕ} (hp : Nat.Prime p) :
    ¬ HasCDOs (AffineLQ (ZMod p) 0 (AddEquiv.refl (ZMod p)) 1) := fun h ↦ by
  have h01_val : (0 : ZMod p) ≠ 1 := fun h01 ↦
    hp.ne_one (ZMod.one_eq_zero_iff.mp h01.symm)
  have hdis : dis (AffineLQ (ZMod p) 0 (AddEquiv.refl (ZMod p)) 1) = ⊥ :=
    (dis_eq_bot_iff_cayleyKernel_eq_top _).mpr (constOne_cayleyKernel_eq_top p)
  obtain ⟨g, hg, h01⟩ := (isConnectedBy_iff.mp h.isConnectedBy_dis) ⟨0⟩ ⟨1⟩
  rw [hdis, Subgroup.mem_bot] at hg
  rw [hg, Subgroup.coe_one, Equiv.Perm.one_apply] at h01
  exact h01_val (congrArg AffineLQ.val h01)

theorem constOne_not_hasCDSg {p : ℕ} (hp : Nat.Prime p) :
    ¬ HasCDSg (AffineLQ (ZMod p) 0 (AddEquiv.refl (ZMod p)) 1) := fun h ↦ by
  have h01_val : (0 : ZMod p) ≠ 1 := fun h01 ↦
    hp.ne_one (ZMod.one_eq_zero_iff.mp h01.symm)
  have hf := h.isFaithful
  rw [isFaithful_def, constOne_cayleyKernel_eq_top p] at hf
  have h01 : (⊤ : Setoid (AffineLQ (ZMod p) 0 (AddEquiv.refl (ZMod p)) 1)) ⟨0⟩ ⟨1⟩ := trivial
  rw [hf, Setoid.bot_def] at h01
  exact h01_val (congrArg AffineLQ.val h01)

end AffineLQ

end SimpleClassificationComplements

/-! ### Quotient Descent of `cayleySetoid` (`Galois_3.tex:636`) -/

section CayleySetoidQuotientDescent

/-- Quotient descent of injectivity of `cayleySetoid` on `Admissible Q` via diagram `(5)`
(`Galois_3.tex:636`). -/
theorem cayleySetoid_quot_injective_of_injective {Q : Type*} [LeftQuasigroup Q]
    (hinj : Function.Injective (fun N : Admissible Q ↦ cayleySetoid N.toSubgroup))
    (α : Con Q) :
    Function.Injective (fun K : Admissible (Quot α) ↦ cayleySetoid K.toSubgroup) :=
  fun K₁ K₂ heq ↦ by
    let N₁ := (admissibleCorrespondence α).symm K₁
    let N₂ := (admissibleCorrespondence α).symm K₂
    have hq₁ := (diagram_cayleySetoid_quot α N₁.2).symm
    have hq₂ := (diagram_cayleySetoid_quot α N₂.2).symm
    have hK₁ : admissibleCorrespondence α N₁ = K₁ :=
      (admissibleCorrespondence α).apply_symm_apply K₁
    have hK₂ : admissibleCorrespondence α N₂ = K₂ :=
      (admissibleCorrespondence α).apply_symm_apply K₂
    have heq' : cayleySetoid (admissibleCorrespondence α N₁).toSubgroup =
        cayleySetoid (admissibleCorrespondence α N₂).toSubgroup := by
      simpa [hK₁, hK₂] using heq
    rw [hq₁, hq₂] at heq'
    have hs : cayleySetoid N₁.1.toSubgroup = cayleySetoid N₂.1.toSubgroup := by
      ext x y
      have h := Setoid.ext_iff.mp heq' (quotMk α x) (quotMk α y)
      simpa [quotSetoid_rel] using h
    have hN : N₁ = N₂ := Subtype.ext (hinj hs)
    simpa [N₁, N₂] using congrArg (admissibleCorrespondence α) hN

private def pairSetoid {Q : Type*} (a b : Q) : Setoid Q where
  r u v := u = v ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a)
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by rintro u v (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> tauto
      trans := by
        rintro u v w (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
          simp_all }

private lemma pair_mul_eq_of_surjective {Q : Type*} [LeftQuasigroup Q]
    (hsurj : Function.Surjective (fun N : Admissible Q ↦ cayleySetoid N.toSubgroup))
    (hf : IsFaithful Q) {a b : Q} (hab : a ≠ b) (w : Q) :
    (w * a = a ∧ w * b = b) ∨ (w * a = b ∧ w * b = a) := by
  obtain ⟨N, hN⟩ := hsurj (pairSetoid a b)
  change cayleySetoid N.toSubgroup = pairSetoid a b at hN
  let g : lmlt Q := leftMulGen a * (leftMulGen b)⁻¹
  have hgN : g ∈ N := by
    have hrel : cayleySetoid N.toSubgroup a b := by
      rw [hN]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    exact (cayleySetoid_rel N.toSubgroup).mp hrel
  have hg_ne1 : g ≠ 1 := fun h1 ↦ by
    have heq : LeftQuasigroup.leftMulPerm a = LeftQuasigroup.leftMulPerm b := by
      have h' := congrArg Subtype.val h1
      change LeftQuasigroup.leftMulPerm a * (LeftQuasigroup.leftMulPerm b)⁻¹ = 1 at h'
      exact mul_inv_eq_one.mp h'
    exact hab (isFaithful_iff.mp hf a b heq)
  have hga_or_b : g.1 a = b := by
    have horb : (pairSetoid a b) (g.1 a) a := by
      rw [← hN]; exact N.orbit_le_cayley ⟨g, hgN, rfl⟩
    rcases horb with hga | ⟨_, h2⟩ | ⟨h1, _⟩
    · exfalso; apply hg_ne1; apply Subtype.ext; ext u
      by_cases hua : u = a
      · simpa [hua] using hga
      · by_cases hub : u = b
        · have horb_b : (pairSetoid a b) (g.1 b) b := by
            rw [← hN]; exact N.orbit_le_cayley ⟨g, hgN, rfl⟩
          rcases horb_b with hgb | ⟨hgb, _⟩ | ⟨_, h2⟩
          · simpa [hub] using hgb
          · exfalso; exact hab (g.1.injective (hga.trans hgb.symm))
          · exact False.elim (hab h2.symm)
        · have horb_u : (pairSetoid a b) (g.1 u) u := by
            rw [← hN]; exact N.orbit_le_cayley ⟨g, hgN, rfl⟩
          rcases horb_u with hgu | ⟨_, h2⟩ | ⟨_, h2⟩
          · exact hgu
          · exact False.elim (hub h2)
          · exact False.elim (hua h2)
    · exact False.elim (hab h2)
    · exact h1
  let k : lmlt Q := leftMulGen w * g * (leftMulGen w)⁻¹
  have hkN : k ∈ N := N.normal.conj_mem g hgN (leftMulGen w)
  have horb_w : (pairSetoid a b) (k.1 (w * a)) (w * a) := by
    rw [← hN]; exact N.orbit_le_cayley ⟨k, hkN, rfl⟩
  have hk_val : k.1 (w * a) = w * b := by
    change (leftMulGen w).1 (g.1 ((leftMulGen w)⁻¹.1 (w * a))) = w * b
    rw [leftMulGen_inv_apply, LeftQuasigroup.ldiv_mul_cancel, hga_or_b, leftMulGen_apply]
  rw [hk_val] at horb_w
  rcases horb_w with heq | ⟨hwb, hwa⟩ | ⟨hwb, hwa⟩
  · exfalso; exact hab ((LeftQuasigroup.leftMulPerm w).injective heq.symm)
  · exact Or.inr ⟨hwa, hwb⟩
  · exact Or.inl ⟨hwa, hwb⟩

/-- Literally onto `Equiv(Q)` (`Setoid Q`) fails whenever `|Q| ≥ 3` (`Galois_3.tex:636`). -/
theorem not_surjective_cayleySetoid_of_three_ne {Q : Type*} [LeftQuasigroup Q]
    (h3 : ∃ x y z : Q, x ≠ y ∧ x ≠ z ∧ y ≠ z) :
    ¬ Function.Surjective (fun N : Admissible Q ↦ cayleySetoid N.toSubgroup) := fun hsurj ↦ by
  obtain ⟨x, y, z, hxy, hxz, hyz⟩ := h3
  have hf : IsFaithful Q := by
    obtain ⟨N₀, hN₀⟩ := hsurj ⊥
    change cayleySetoid N₀.toSubgroup = ⊥ at hN₀
    rw [isFaithful_def, cayleyKernel_def]
    exact le_antisymm (le_trans (cayleySetoid_mono bot_le) (le_of_eq hN₀)) bot_le
  have hfix_x : ∀ w : Q, w * x = x := fun w ↦ by
    rcases pair_mul_eq_of_surjective hsurj hf hxy w with ⟨hx, _⟩ | ⟨hx, _⟩
    · exact hx
    · rcases pair_mul_eq_of_surjective hsurj hf hxz w with ⟨hx', _⟩ | ⟨hx', _⟩
      · exact hx'
      · exact False.elim (hyz (hx.symm.trans hx'))
  have hldiv : LeftQuasigroup.ldiv y x = x := by
    have h1 := congrArg (LeftQuasigroup.ldiv y) (hfix_x y)
    rw [LeftQuasigroup.ldiv_mul_cancel] at h1
    exact h1.symm
  have hgx : (leftMulGen x * (leftMulGen y)⁻¹).1 x = x := by
    change x * LeftQuasigroup.ldiv y x = x
    rw [hldiv, hfix_x x]
  obtain ⟨N, hN⟩ := hsurj (pairSetoid x y)
  change cayleySetoid N.toSubgroup = pairSetoid x y at hN
  have hgN : leftMulGen x * (leftMulGen y)⁻¹ ∈ N := by
    have hrel : cayleySetoid N.toSubgroup x y := by
      rw [hN]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    exact (cayleySetoid_rel N.toSubgroup).mp hrel
  have hg_ne1 : leftMulGen x * (leftMulGen y)⁻¹ ≠ 1 := fun h1 ↦ by
    have heq : LeftQuasigroup.leftMulPerm x = LeftQuasigroup.leftMulPerm y := by
      have h' := congrArg Subtype.val h1
      change LeftQuasigroup.leftMulPerm x * (LeftQuasigroup.leftMulPerm y)⁻¹ = 1 at h'
      exact mul_inv_eq_one.mp h'
    exact hxy (isFaithful_iff.mp hf x y heq)
  apply hg_ne1; apply Subtype.ext; ext u
  by_cases hux : u = x
  · simpa [hux] using hgx
  · by_cases huy : u = y
    · have horb_y : (pairSetoid x y) ((leftMulGen x * (leftMulGen y)⁻¹).1 y) y := by
        rw [← hN]; exact N.orbit_le_cayley ⟨_, hgN, rfl⟩
      rcases horb_y with hgy | ⟨hgy, _⟩ | ⟨_, h2⟩
      · simpa [huy] using hgy
      · exfalso; exact hxy ((leftMulGen x * (leftMulGen y)⁻¹).1.injective (hgx.trans hgy.symm))
      · exact False.elim (hxy h2.symm)
    · have horb_u : (pairSetoid x y) ((leftMulGen x * (leftMulGen y)⁻¹).1 u) u := by
        rw [← hN]; exact N.orbit_le_cayley ⟨_, hgN, rfl⟩
      rcases horb_u with hgu | ⟨_, h2⟩ | ⟨_, h2⟩
      · exact hgu
      · exact False.elim (huy h2)
      · exact False.elim (hux h2)

theorem CounterEx6.cayleySetoid_onto_con :
    ∀ β : Con CounterEx6,
      ∃ N : Admissible CounterEx6, cayleySetoid N.toSubgroup = β.toSetoid := fun β ↦ by
  obtain ⟨e, _, hb⟩ := CounterEx6.hasCDSg
  exact ⟨e β, (hb (e β)).symm.trans (by rw [e.symm_apply_apply])⟩

theorem CounterEx6.not_cayleySetoid_onto_con_quot_alphaProj :
    ¬ (∀ η : Con (Quot CounterEx6.alphaProj),
        ∃ K : Admissible (Quot CounterEx6.alphaProj), cayleySetoid K.toSubgroup = η.toSetoid) :=
  fun h ↦ by
    obtain ⟨K, hK⟩ := h ⊥
    have hf : IsFaithful (Quot CounterEx6.alphaProj) := by
      rw [isFaithful_def, cayleyKernel_def]
      exact le_antisymm (le_trans (cayleySetoid_mono bot_le) (le_of_eq hK)) bot_le
    have hfp : IsFaithful ProjTwo := isFaithful_of_mulEquiv CounterEx6.quotAlphaProjEquivProjTwo hf
    have heq : (⟨0⟩ : ProjTwo) = ⟨1⟩ := isFaithful_iff.mp hfp ⟨0⟩ ⟨1⟩ (by ext z; rfl)
    exact absurd (congrArg ProjTwo.val heq) (by decide)

/-- Disproof of quotient descent for `"onto Con"` of `cayleySetoid` (`Galois_3.tex:636`):
`CounterEx6` has `cayleySetoid` surjective onto `Con CounterEx6`, whereas `Quot alphaProj ≃*
ProjTwo` misses `⊥ : Con`. -/
theorem refuted_cayleySetoid_onto_con_quot :
    ¬ (∀ (Q : Type) [LeftQuasigroup Q],
        (∀ β : Con Q, ∃ N : Admissible Q, cayleySetoid N.toSubgroup = β.toSetoid) →
        ∀ α : Con Q, ∀ η : Con (Quot α),
          ∃ K : Admissible (Quot α), cayleySetoid K.toSubgroup = η.toSetoid) := fun h ↦
  CounterEx6.not_cayleySetoid_onto_con_quot_alphaProj
    (h CounterEx6 CounterEx6.cayleySetoid_onto_con CounterEx6.alphaProj)

/-- Sharp repair of quotient descent for `"onto Con"` of `cayleySetoid` (`Galois_3.tex:636`):
when `disRelCon α = disUpperCon α`, surjectivity of `cayleySetoid` onto congruences descends
to `Quot α`. -/
theorem cayleySetoid_quot_onto_con_of_disRel_eq_disUpper {Q : Type*} [LeftQuasigroup Q]
    (hsurj : ∀ β : Con Q, ∃ N : Admissible Q, cayleySetoid N.toSubgroup = β.toSetoid)
    {α : Con Q} (hdis : disRelCon α = disUpperCon α) (η : Con (Quot α)) :
    ∃ K : Admissible (Quot α), cayleySetoid K.toSubgroup = η.toSetoid := by
  let β := (conCorrespondence α).symm η
  obtain ⟨N, hN⟩ := hsurj β.1
  have hle_rel : disRelCon α ≤ N := by
    change disRel α.toSetoid ≤ N.toSubgroup
    refine (galoisConnection_disRel_cayleySetoid Q α.toSetoid ⟨N.toSubgroup, N.normal⟩).mpr ?_
    change α.toSetoid ≤ cayleySetoid N.toSubgroup
    rw [hN]; exact β.2
  have hle : disUpperCon α ≤ N := hdis ▸ hle_rel
  refine ⟨admissibleCorrespondence α ⟨N, hle⟩, ?_⟩
  rw [← diagram_cayleySetoid_quot α hle]
  have he : quotCon β.2 = η := (conCorrespondence α).apply_symm_apply η
  rw [← he]
  ext q₁ q₂
  induction q₁ using quotInduction with | h x
  induction q₂ using quotInduction with | h y
  simp only [quotSetoid_rel]
  exact (Setoid.ext_iff.mp hN x y).trans (quotCon_rel β.2 x y).symm

end CayleySetoidQuotientDescent

/-! ### Sharp Repair and Disproof for Quotient Surjectivity of `disUpperCon` (`Galois_3.tex:541`) -/

section DisUpperQuotientDescent

/-- Sharp repair of `"resp. onto"` at `Galois_3.tex:541`: surjectivity of `disUpperCon`
descends to `Quot α` whenever $\mathcal{O}_{\mathrm{Dis}^\alpha} = \alpha$. -/
theorem disUpperCon_quot_surjective_of_orbitCongruence_eq {Q : Type*} [LeftQuasigroup Q]
    (hsurj : Function.Surjective (disUpperCon (Q := Q))) (α : Con Q)
    (horb : orbitCongruence (disUpperCon α) = α) :
    Function.Surjective (disUpperCon (Q := Quot α)) := fun K ↦ by
  let N := (admissibleCorrespondence α).symm K
  obtain ⟨β, hβ⟩ := hsurj N.1
  have hle : disUpperCon α ≤ disUpperCon β := hβ ▸ N.2
  have hαβ : α ≤ β := by
    calc α = orbitCongruence (disUpperCon α) := horb.symm
      _ ≤ orbitCongruence (disUpperCon β) := orbitCongruence_mono hle
      _ ≤ β := orbitCongruence_disUpperCon_le β
  refine ⟨quotCon hαβ, ?_⟩
  rw [← diagram_disUpper_quot hαβ]
  have hsub : (⟨disUpperCon β, disUpperCon_mono hαβ⟩ :
      {M : Admissible Q // disUpperCon α ≤ M}) = N := Subtype.ext hβ
  rw [hsub]
  exact (admissibleCorrespondence α).apply_symm_apply K

/-- In particular, if `Q` is sharp, surjectivity of `disUpperCon` descends to every quotient. -/
theorem disUpperCon_quot_surjective_of_isSharp {Q : Type*} [LeftQuasigroup Q]
    (hsurj : Function.Surjective (disUpperCon (Q := Q))) (hsharp : IsSharp Q) (α : Con Q) :
    Function.Surjective (disUpperCon (Q := Quot α)) :=
  disUpperCon_quot_surjective_of_orbitCongruence_eq hsurj α
    (isSharp_iff_orbit_disRel_and_disUpper.mp hsharp α).2

/-- `CounterEx6` fails surjectivity of `disUpperCon`. -/
theorem CounterEx6.not_disUpperCon_surjective :
    ¬ Function.Surjective (disUpperCon (Q := CounterEx6)) := fun hsurj ↦ by
  obtain ⟨γ, hγ⟩ := hsurj (disRelCon CounterEx6.alphaProj)
  obtain ⟨e, he, hb⟩ := CounterEx6.hasCDSg
  have hcay : cayleySetoid (disRelCon CounterEx6.alphaProj).toSubgroup =
      CounterEx6.alphaProj.toSetoid := by
    have hs := hb (e CounterEx6.alphaProj)
    rw [e.symm_apply_apply, he] at hs
    exact hs.symm
  have hle_alpha : γ ≤ CounterEx6.alphaProj := by
    have h1 := le_cayleySetoid_disUpper γ
    change γ.toSetoid ≤ cayleySetoid (disUpperCon γ).toSubgroup at h1
    rw [hγ, hcay] at h1
    exact h1
  rcases CounterEx6.con_eq_bot_or_alphaProj_or_top γ with rfl | rfl | rfl
  · rw [disUpperCon_bot] at hγ
    have hmem : leftMulGen (⟨0, 0⟩ : CounterEx6) * (leftMulGen (⟨0, 1⟩ : CounterEx6))⁻¹ ∈
        (disRelCon CounterEx6.alphaProj).toSubgroup :=
      leftMulGen_mul_inv_mem_disRel rfl
    rw [← hγ, Admissible.toSubgroup_bot, Subgroup.mem_bot] at hmem
    have hval := congrArg (fun g : lmlt CounterEx6 ↦ (g.1 ⟨0, 0⟩).snd) hmem
    exact absurd hval (by decide)
  · have hmem : leftMulGen (⟨1, 0⟩ : CounterEx6) * (leftMulGen (⟨0, 0⟩ : CounterEx6))⁻¹ ∈
        (disUpperCon CounterEx6.alphaProj).toSubgroup := by
      refine ⟨leftMulGen_mul_inv_mem_disRel trivial, fun ⟨j, b⟩ ↦ ?_⟩
      change ((⟨1, 0⟩ : CounterEx6) * LeftQuasigroup.ldiv ⟨0, 0⟩ ⟨j, b⟩).fst = j
      rfl
    rw [hγ] at hmem
    have hrel : cayleySetoid (disRelCon CounterEx6.alphaProj).toSubgroup ⟨1, 0⟩ ⟨0, 0⟩ :=
      (cayleySetoid_rel _).mpr hmem
    rw [hcay] at hrel
    exact absurd (show (1 : Fin 2) = 0 from hrel) (by decide)
  · exact CounterEx6.alphaProj_ne_top (top_le_iff.mp hle_alpha)

/-- Eighteen-element left quasigroup on `Fin 2 × ZMod 3 × ZMod 3` with
`(i, a, u) * (j, b, v) = (j, 2 * b - a + δ(i, j), 2 * v - a)` where `δ(1, 0) = 1`.
`disUpperCon` is surjective on `CE18`, while `Quot CE18.alpha ≃* CounterEx6` fails
surjectivity of `disUpperCon`, refuting the `"resp. onto"` claim at `Galois_3.tex:541`. -/
@[ext]
structure CE18 : Type where
  /-- Fiber index in `Fin 2`. -/
  fst : Fin 2
  /-- Base coordinate in `ZMod 3`. -/
  snd : ZMod 3
  /-- Fiber coordinate in `ZMod 3`. -/
  trd : ZMod 3
  deriving DecidableEq, Fintype, Inhabited

namespace CE18

instance instLeftQuasigroup : LeftQuasigroup CE18 where
  mul x y := ⟨y.fst, 2 * y.snd - x.snd + if x.fst = 1 ∧ y.fst = 0 then 1 else 0,
    2 * y.trd - x.snd⟩
  ldiv x y := ⟨y.fst, 2 * (y.snd + x.snd - if x.fst = 1 ∧ y.fst = 0 then 1 else 0),
    2 * (y.trd + x.snd)⟩
  mul_ldiv_cancel x y := by
    have h2 : (2 : ZMod 3) = -1 := rfl
    ext
    · rfl
    · change 2 * (2 * (y.snd + x.snd - if x.fst = 1 ∧ y.fst = 0 then 1 else 0)) -
        x.snd + (if x.fst = 1 ∧ y.fst = 0 then 1 else 0) = y.snd
      rw [h2]; ring
    · change 2 * (2 * (y.trd + x.snd)) - x.snd = y.trd
      rw [h2]; ring
  ldiv_mul_cancel x y := by
    have h2 : (2 : ZMod 3) = -1 := rfl
    ext
    · rfl
    · change 2 * (2 * y.snd - x.snd + (if x.fst = 1 ∧ y.fst = 0 then 1 else 0) +
        x.snd - if x.fst = 1 ∧ y.fst = 0 then 1 else 0) = y.snd
      rw [h2]; ring
    · change 2 * (2 * y.trd - x.snd + x.snd) = y.trd
      rw [h2]; ring

@[simp] theorem mul_fst (x y : CE18) : (x * y).fst = y.fst := rfl
@[simp] theorem mul_snd (x y : CE18) :
    (x * y).snd = 2 * y.snd - x.snd + (if x.fst = 1 ∧ y.fst = 0 then 1 else 0) := rfl
@[simp] theorem mul_trd (x y : CE18) : (x * y).trd = 2 * y.trd - x.snd := rfl
@[simp] theorem ldiv_fst (x y : CE18) : (LeftQuasigroup.ldiv x y).fst = y.fst := rfl
@[simp] theorem ldiv_snd (x y : CE18) :
    (LeftQuasigroup.ldiv x y).snd =
      2 * (y.snd + x.snd - (if x.fst = 1 ∧ y.fst = 0 then 1 else 0)) := rfl
@[simp] theorem ldiv_trd (x y : CE18) :
    (LeftQuasigroup.ldiv x y).trd = 2 * (y.trd + x.snd) := rfl

theorem nontrivial : Nontrivial CE18 := ⟨⟨⟨0, 0, 0⟩, ⟨0, 0, 1⟩, by decide⟩⟩

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

private lemma zmod3_sq {s : ZMod 3} (hs : s ≠ 0) : s * s = 1 := by revert s hs; decide

/-- Congruence `alpha` projecting onto `CounterEx6`: `(i, a, u) ~ (j, b, v) ↔ i = j ∧ a = b`. -/
@[expose] def alpha : Con CE18 :=
  Con.mk'
    ⟨fun x y ↦ x.fst = y.fst ∧ x.snd = y.snd,
      ⟨fun _ ↦ ⟨rfl, rfl⟩, fun h ↦ ⟨h.1.symm, h.2.symm⟩,
       fun h₁ h₂ ↦ ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩⟩⟩
    (fun {x₁ x₂ y₁ y₂} hx hy ↦ ⟨hy.1, by simp [hx.1, hx.2, hy.1, hy.2]⟩)
    (fun {x₁ x₂ y₁ y₂} hx hy ↦ ⟨hy.1, by simp [hx.1, hx.2, hy.1, hy.2]⟩)

@[simp] theorem alpha_rel (x y : CE18) : alpha x y ↔ x.fst = y.fst ∧ x.snd = y.snd := Iff.rfl

/-- Congruence `beta` equating `(i, a, u) ~ (j, b, v) ↔ i = j ∧ a - u = b - v`. -/
@[expose] def beta : Con CE18 :=
  Con.mk'
    ⟨fun x y ↦ x.fst = y.fst ∧ x.snd - x.trd = y.snd - y.trd,
      ⟨fun _ ↦ ⟨rfl, rfl⟩, fun h ↦ ⟨h.1.symm, h.2.symm⟩,
       fun h₁ h₂ ↦ ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩⟩⟩
    (fun {x₁ x₂ y₁ y₂} hx hy ↦ by
      refine ⟨hy.1, ?_⟩
      simp only [mul_snd, mul_trd, hx.1, hy.1]
      have hsub : 2 * y₁.snd - x₁.snd + (if x₂.fst = 1 ∧ y₂.fst = 0 then 1 else 0) -
          (2 * y₁.trd - x₁.snd) =
          2 * (y₁.snd - y₁.trd) + (if x₂.fst = 1 ∧ y₂.fst = 0 then 1 else 0) := by ring
      have hsub2 : 2 * y₂.snd - x₂.snd + (if x₂.fst = 1 ∧ y₂.fst = 0 then 1 else 0) -
          (2 * y₂.trd - x₂.snd) =
          2 * (y₂.snd - y₂.trd) + (if x₂.fst = 1 ∧ y₂.fst = 0 then 1 else 0) := by ring
      rw [hsub, hsub2, hy.2])
    (fun {x₁ x₂ y₁ y₂} hx hy ↦ by
      refine ⟨hy.1, ?_⟩
      simp only [ldiv_snd, ldiv_trd, hx.1, hy.1]
      have hsub1 : 2 * (y₁.snd + x₁.snd - if x₂.fst = 1 ∧ y₂.fst = 0 then 1 else 0) -
          2 * (y₁.trd + x₁.snd) =
          2 * (y₁.snd - y₁.trd - if x₂.fst = 1 ∧ y₂.fst = 0 then 1 else 0) := by ring
      have hsub2 : 2 * (y₂.snd + x₂.snd - if x₂.fst = 1 ∧ y₂.fst = 0 then 1 else 0) -
          2 * (y₂.trd + x₂.snd) =
          2 * (y₂.snd - y₂.trd - if x₂.fst = 1 ∧ y₂.fst = 0 then 1 else 0) := by ring
      rw [hsub1, hsub2, hy.2])

@[simp] theorem beta_rel (x y : CE18) :
    beta x y ↔ x.fst = y.fst ∧ x.snd - x.trd = y.snd - y.trd := Iff.rfl

private def shift18 (t₀ t₁ s : ZMod 3) : Equiv.Perm CE18 where
  toFun x := ⟨x.fst, x.snd + (if x.fst = 0 then t₀ else t₁), x.trd + s⟩
  invFun x := ⟨x.fst, x.snd - (if x.fst = 0 then t₀ else t₁), x.trd - s⟩
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp

@[simp] private lemma shift18_apply (t₀ t₁ s : ZMod 3) (x : CE18) :
    shift18 t₀ t₁ s x = ⟨x.fst, x.snd + (if x.fst = 0 then t₀ else t₁), x.trd + s⟩ := rfl

private lemma shift18_zero : shift18 0 0 0 = 1 := by ext ⟨i, b, v⟩ <;> simp

private lemma shift18_mul (a₀ a₁ s₁ b₀ b₁ s₂ : ZMod 3) :
    shift18 a₀ a₁ s₁ * shift18 b₀ b₁ s₂ = shift18 (a₀ + b₀) (a₁ + b₁) (s₁ + s₂) := by
  ext ⟨i, b, v⟩
  · rfl
  · rcases fin2_cases i with rfl | rfl <;> simp <;> ring
  · simp; ring

private lemma shift18_inv (t₀ t₁ s : ZMod 3) :
    (shift18 t₀ t₁ s)⁻¹ = shift18 (-t₀) (-t₁) (-s) :=
  (mul_eq_one_iff_eq_inv.mp (by
    rw [shift18_mul, neg_add_cancel, neg_add_cancel, neg_add_cancel, shift18_zero])).symm

private lemma shift18_zmod_pow (u : lmlt CE18) (a b s : ZMod 3) (hu : u.1 = shift18 a b s)
    (m : ZMod 3) : (u ^ m.val).1 = shift18 (m * a) (m * b) (m * s) := by
  have hpow : ∀ n : ℕ, (u ^ n).1 = shift18 (n * a) (n * b) (n * s) := fun n ↦ by
    induction n with
    | zero => simpa using shift18_zero.symm
    | succ n ih =>
      rw [pow_succ, Subgroup.coe_mul, ih, hu, shift18_mul]
      simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  rw [hpow m.val, ZMod.natCast_zmod_val]

private lemma leftMulGen_mul_inv_eq_shift18 (x y : CE18) :
    (leftMulGen x * (leftMulGen y)⁻¹).1 =
      shift18 (y.snd - x.snd + (if x.fst = 1 then 1 else 0) - if y.fst = 1 then 1 else 0)
        (y.snd - x.snd) (y.snd - x.snd) := by
  have h2 : (2 : ZMod 3) = -1 := rfl
  ext ⟨j, b, v⟩
  · rfl
  · change (x * LeftQuasigroup.ldiv y ⟨j, b, v⟩).snd = _
    rcases fin2_cases j with rfl | rfl
    · rcases fin2_cases x.fst with hx | hx <;> rcases fin2_cases y.fst with hy | hy <;>
        simp [hx, hy, h2] <;> ring
    · simp [h2]; ring
  · change (x * LeftQuasigroup.ldiv y ⟨j, b, v⟩).trd = _
    simp [h2]; ring

private lemma conj_shift18_lmlt (k : lmlt CE18) :
    (∀ t₀ t₁ s : ZMod 3, k.1 * shift18 t₀ t₁ s * (k⁻¹).1 = shift18 t₀ t₁ s) ∨
      (∀ t₀ t₁ s : ZMod 3, k.1 * shift18 t₀ t₁ s * (k⁻¹).1 = shift18 (-t₀) (-t₁) (-s)) := by
  induction k using lmlt_induction with
  | hgen u =>
    right; intro t₀ t₁ s; have h2 : (2 : ZMod 3) = -1 := rfl
    ext ⟨j, b, v⟩
    · rfl
    · change (u * ⟨j, (LeftQuasigroup.ldiv u ⟨j, b, v⟩).snd + if j = 0 then t₀ else t₁,
        (LeftQuasigroup.ldiv u ⟨j, b, v⟩).trd + s⟩).snd = _
      rcases fin2_cases j with rfl | rfl <;> simp [h2] <;> ring
    · change (u * ⟨j, (LeftQuasigroup.ldiv u ⟨j, b, v⟩).snd + if j = 0 then t₀ else t₁,
        (LeftQuasigroup.ldiv u ⟨j, b, v⟩).trd + s⟩).trd = _
      simp [h2]; ring
  | hone => left; intro _ _ _; simp
  | hmul a b iha ihb =>
    have hassoc : ∀ t₀ t₁ s : ZMod 3, (a * b).1 * shift18 t₀ t₁ s * ((a * b)⁻¹).1 =
        a.1 * (b.1 * shift18 t₀ t₁ s * (b⁻¹).1) * (a⁻¹).1 := fun _ _ _ ↦ by
      simp only [Subgroup.coe_mul, mul_inv_rev, mul_assoc]
    rcases iha with ha | ha <;> rcases ihb with hb | hb
    · left; intro t₀ t₁ s; rw [hassoc, hb, ha]
    · right; intro t₀ t₁ s; rw [hassoc, hb, ha]
    · right; intro t₀ t₁ s; rw [hassoc, hb, ha]
    · left; intro t₀ t₁ s; rw [hassoc, hb, ha, neg_neg, neg_neg, neg_neg]
  | hinv a iha =>
    have hc : ∀ a₀ a₁ s₁ b₀ b₁ s₂ : ZMod 3,
        a.1 * shift18 a₀ a₁ s₁ * (a⁻¹).1 = shift18 b₀ b₁ s₂ →
        (a⁻¹).1 * shift18 b₀ b₁ s₂ * ((a⁻¹)⁻¹).1 = shift18 a₀ a₁ s₁ :=
      fun a₀ a₁ s₁ b₀ b₁ s₂ h ↦ by
        have ha1 : (a⁻¹).1 * a.1 = 1 := by rw [← Subgroup.coe_mul, inv_mul_cancel]; rfl
        rw [inv_inv, ← h]
        calc (a⁻¹).1 * (a.1 * shift18 a₀ a₁ s₁ * (a⁻¹).1) * a.1
            = ((a⁻¹).1 * a.1) * shift18 a₀ a₁ s₁ * ((a⁻¹).1 * a.1) := by simp only [mul_assoc]
          _ = shift18 a₀ a₁ s₁ := by rw [ha1, one_mul, mul_one]
    rcases iha with ha | ha
    · left; intro t₀ t₁ s; exact hc t₀ t₁ s t₀ t₁ s (ha t₀ t₁ s)
    · right; intro t₀ t₁ s
      exact hc (-t₀) (-t₁) (-s) t₀ t₁ s (by simpa [neg_neg] using ha (-t₀) (-t₁) (-s))

private lemma mem_dis_iff_shift18 {g : lmlt CE18} :
    g ∈ dis CE18 ↔ ∃ t₀ t₁ : ZMod 3, g.1 = shift18 t₀ t₁ t₁ := by
  refine ⟨fun hg ↦ ?_, fun ⟨t₀, t₁, hg⟩ ↦ ?_⟩
  · rw [dis_def, disRel_def] at hg
    induction hg using Subgroup.closure_induction with
    | mem _ hm =>
      rcases hm with ⟨k, x, y, _, rfl⟩
      change ∃ t₀ t₁, k.1 * (leftMulGen x * (leftMulGen y)⁻¹).1 * (k⁻¹).1 = shift18 t₀ t₁ t₁
      rw [leftMulGen_mul_inv_eq_shift18]
      rcases conj_shift18_lmlt k with hk | hk
      · exact ⟨_, _, hk _ _ _⟩
      · exact ⟨_, _, hk _ _ _⟩
    | one => exact ⟨0, 0, shift18_zero.symm⟩
    | mul _ _ _ _ iha ihb =>
      obtain ⟨a₀, a₁, ha⟩ := iha; obtain ⟨b₀, b₁, hb⟩ := ihb
      exact ⟨a₀ + b₀, a₁ + b₁, by rw [Subgroup.coe_mul, ha, hb, shift18_mul]⟩
    | inv _ _ iha =>
      obtain ⟨a₀, a₁, ha⟩ := iha
      exact ⟨-a₀, -a₁, by rw [Subgroup.coe_inv, ha, shift18_inv]⟩
  · let u := leftMulGen (⟨0, 0, 0⟩ : CE18) * (leftMulGen (⟨0, t₁, 0⟩ : CE18))⁻¹
    let v := leftMulGen (⟨1, 0, 0⟩ : CE18) * (leftMulGen (⟨0, 0, 0⟩ : CE18))⁻¹
    have hu_eq : u.1 = shift18 t₁ t₁ t₁ := by
      simpa [u] using leftMulGen_mul_inv_eq_shift18 ⟨0, 0, 0⟩ ⟨0, t₁, 0⟩
    have hv_eq : v.1 = shift18 1 0 0 := by
      simpa [v] using leftMulGen_mul_inv_eq_shift18 ⟨1, 0, 0⟩ ⟨0, 0, 0⟩
    have heqv : u * v ^ (t₀ - t₁).val = g := Subtype.ext (by
      rw [Subgroup.coe_mul, hu_eq, shift18_zmod_pow v 1 0 0 hv_eq (t₀ - t₁), mul_one, mul_zero,
        shift18_mul, add_sub_cancel, add_zero, hg])
    rw [← heqv]
    exact (dis CE18).mul_mem (leftMulGen_mul_inv_mem_disRel trivial)
      ((dis CE18).pow_mem (leftMulGen_mul_inv_mem_disRel trivial) _)

private lemma disUpperCon_beta_mem_iff {g : lmlt CE18} :
    g ∈ disUpperCon beta ↔ ∃ s : ZMod 3, g.1 = shift18 s s s := by
  refine ⟨fun ⟨hg, hrel⟩ ↦ ?_, fun ⟨s, hs⟩ ↦ ⟨mem_dis_iff_shift18.mpr ⟨s, s, hs⟩, fun x ↦ ?_⟩⟩
  · obtain ⟨t₀, t₁, hg_shift⟩ := mem_dis_iff_shift18.mp hg
    have h0 := hrel ⟨0, 0, 0⟩
    change beta (g.1 ⟨0, 0, 0⟩) ⟨0, 0, 0⟩ at h0
    rw [show g.1 ⟨0, 0, 0⟩ = shift18 t₀ t₁ t₁ ⟨0, 0, 0⟩ from
      DFunLike.congr_fun hg_shift ⟨0, 0, 0⟩] at h0
    simp only [shift18_apply, ite_true, zero_add, beta_rel, sub_self] at h0
    have heq : t₀ = t₁ := sub_eq_zero.mp h0.2
    exact ⟨t₁, heq ▸ hg_shift⟩
  · change beta (g.1 x) x
    rw [show g.1 x = shift18 s s s x from DFunLike.congr_fun hs x]
    rcases fin2_cases x.fst with hx | hx <;> simp [hx]

private lemma admissible_eq_bot_or_beta_or_top (N : Admissible CE18) :
    N = ⊥ ∨ N = disUpperCon beta ∨ N = ⊤ := by
  by_cases hle : N ≤ disUpperCon beta
  · by_cases hbot : N = ⊥
    · exact Or.inl hbot
    · right; left; refine le_antisymm hle ?_
      have hex : ∃ g ∈ N, g ≠ 1 := by
        by_contra hn; push Not at hn; apply hbot; apply Admissible.ext; intro g
        exact ⟨fun hg ↦ Subgroup.mem_bot.mpr (hn g hg), fun hg ↦
          (Subgroup.mem_bot.mp hg).symm ▸ N.toSubgroup.one_mem⟩
      obtain ⟨g, hgN, hg1⟩ := hex
      obtain ⟨s, hs⟩ := disUpperCon_beta_mem_iff.mp (hle hgN)
      have hs0 : s ≠ 0 := fun h0 ↦ hg1 (Subtype.ext (by rw [hs, h0, shift18_zero]; rfl))
      let w₁ := g ^ s.val
      have hw₁N : w₁ ∈ N := N.toSubgroup.pow_mem hgN _
      have hw₁ : w₁.1 = shift18 1 1 1 := by rw [shift18_zmod_pow g s s s hs s, zmod3_sq hs0]
      intro g' hg'; obtain ⟨t, ht⟩ := disUpperCon_beta_mem_iff.mp hg'
      have heq : w₁ ^ t.val = g' :=
        Subtype.ext (by rw [shift18_zmod_pow w₁ 1 1 1 hw₁ t, mul_one, ht])
      rw [← heq]; exact N.toSubgroup.pow_mem hw₁N _
  · right; right; refine eq_top_iff.mpr ?_
    have hex : ∃ g ∈ N, g ∉ disUpperCon beta := by
      by_contra hn; push Not at hn; exact hle fun g hg ↦ hn g hg
    obtain ⟨g, hgN, hg_not⟩ := hex
    obtain ⟨t₀, t₁, hg_shift⟩ := mem_dis_iff_shift18.mp (N.le_dis hgN)
    have hne : t₀ ≠ t₁ := fun heq ↦
      hg_not (disUpperCon_beta_mem_iff.mpr ⟨t₁, by rw [hg_shift, ← heq]⟩)
    have hdiag : ∃ s : ZMod 3, s ≠ 0 ∧ ∃ u ∈ N, u.1 = shift18 s s s := by
      by_cases ht0 : t₀ = 0
      · have ht1 : t₁ ≠ 0 := fun h ↦ hne (ht0.trans h.symm)
        exact ⟨-t₁, neg_ne_zero.mpr ht1, leftMulGen ⟨1, t₁, t₁⟩ * (leftMulGen ⟨1, 0, 0⟩)⁻¹,
          N.orbit_le_cayley ⟨g, hgN, by rw [hg_shift]; ext <;> simp⟩,
          by simpa using leftMulGen_mul_inv_eq_shift18 ⟨1, t₁, t₁⟩ ⟨1, 0, 0⟩⟩
      · exact ⟨-t₀, neg_ne_zero.mpr ht0, leftMulGen ⟨0, t₀, t₁⟩ * (leftMulGen ⟨0, 0, 0⟩)⁻¹,
          N.orbit_le_cayley ⟨g, hgN, by rw [hg_shift]; ext <;> simp⟩,
          by simpa using leftMulGen_mul_inv_eq_shift18 ⟨0, t₀, t₁⟩ ⟨0, 0, 0⟩⟩
    obtain ⟨s, hs0, u, huN, hu⟩ := hdiag
    let w₁ := u ^ s.val
    have hw₁N : w₁ ∈ N := N.toSubgroup.pow_mem huN _
    have hw₁ : w₁.1 = shift18 1 1 1 := by rw [shift18_zmod_pow u s s s hu s, zmod3_sq hs0]
    let d := g * w₁ ^ (-t₁).val
    have hdN : d ∈ N := N.toSubgroup.mul_mem hgN (N.toSubgroup.pow_mem hw₁N _)
    have hd : d.1 = shift18 (t₀ - t₁) 0 0 := by
      rw [Subgroup.coe_mul, hg_shift, shift18_zmod_pow w₁ 1 1 1 hw₁ (-t₁), mul_one,
        shift18_mul, add_neg_cancel, ← sub_eq_add_neg]
    let w₀ := d ^ (t₀ - t₁).val
    have hw₀N : w₀ ∈ N := N.toSubgroup.pow_mem hdN _
    have hw₀ : w₀.1 = shift18 1 0 0 := by
      rw [shift18_zmod_pow d (t₀ - t₁) 0 0 hd (t₀ - t₁), zmod3_sq (sub_ne_zero.mpr hne), mul_zero]
    intro g' hg'; obtain ⟨a, b, hg'⟩ := mem_dis_iff_shift18.mp hg'
    have heq : w₁ ^ b.val * w₀ ^ (a - b).val = g' := Subtype.ext (by
      rw [Subgroup.coe_mul, shift18_zmod_pow w₁ 1 1 1 hw₁ b,
        shift18_zmod_pow w₀ 1 0 0 hw₀ (a - b), shift18_mul]; simp [hg'])
    rw [← heq]
    exact N.toSubgroup.mul_mem (N.toSubgroup.pow_mem hw₁N _) (N.toSubgroup.pow_mem hw₀N _)

theorem disUpperCon_surjective : Function.Surjective (disUpperCon (Q := CE18)) := fun N ↦ by
  rcases admissible_eq_bot_or_beta_or_top N with rfl | rfl | rfl
  · exact ⟨⊥, disUpperCon_bot CE18⟩
  · exact ⟨beta, rfl⟩
  · exact ⟨⊤, disUpperCon_top⟩

/-- Explicit isomorphism `Quot alpha ≃* CounterEx6`. -/
noncomputable def quotAlphaEquivCounterEx6 : Quot alpha ≃* CounterEx6 :=
  let f : CE18 →ₙ* CounterEx6 := ⟨fun x ↦ ⟨x.fst, x.snd⟩, fun _ _ ↦ rfl⟩
  have hker : Con.ker f = alpha := Congruence.ext fun x y ↦ by
    simp only [Con.ker_rel, alpha_rel, CounterEx6.ext_iff]; rfl
  hker ▸ quotKerEquivOfSurjective f fun ⟨i, a⟩ ↦ ⟨⟨i, a, 0⟩, rfl⟩

theorem not_disUpperCon_surjective_quot_alpha :
    ¬ Function.Surjective (disUpperCon (Q := Quot alpha)) := fun hsurj ↦ by
  let e : Quot alpha ≃* CounterEx6 := quotAlphaEquivCounterEx6
  have he_ldiv : ∀ a b : Quot alpha,
      e (LeftQuasigroup.ldiv a b) = LeftQuasigroup.ldiv (e a) (e b) := fun a b ↦
    MulHom.map_ldiv e.toMulHom a b
  have hes_ldiv : ∀ a b : CounterEx6,
      e.symm (LeftQuasigroup.ldiv a b) = LeftQuasigroup.ldiv (e.symm a) (e.symm b) := fun a b ↦
    MulHom.map_ldiv e.symm.toMulHom a b
  let alphaProjQ : Con (Quot alpha) :=
    Con.mk'
      ⟨fun x y ↦ CounterEx6.alphaProj (e x) (e y),
        ⟨fun _ ↦ CounterEx6.alphaProj.refl _, fun h ↦ CounterEx6.alphaProj.symm h,
         fun h₁ h₂ ↦ CounterEx6.alphaProj.trans h₁ h₂⟩⟩
      (fun hx hy ↦ by
        change CounterEx6.alphaProj (e _) (e _)
        rw [e.map_mul, e.map_mul]; exact CounterEx6.alphaProj.mul_equiv hx hy)
      (fun hx hy ↦ by
        change CounterEx6.alphaProj (e _) (e _)
        rw [he_ldiv, he_ldiv]; exact CounterEx6.alphaProj.ldiv_equiv hx hy)
  obtain ⟨η, hη⟩ := hsurj (disRelCon alphaProjQ)
  let γ : Con CounterEx6 :=
    Con.mk'
      ⟨fun x y ↦ η (e.symm x) (e.symm y),
        ⟨fun _ ↦ η.refl _, fun h ↦ η.symm h, fun h₁ h₂ ↦ η.trans h₁ h₂⟩⟩
      (fun hx hy ↦ by
        change η (e.symm _) (e.symm _)
        rw [e.symm.map_mul, e.symm.map_mul]; exact η.mul_equiv hx hy)
      (fun hx hy ↦ by
        change η (e.symm _) (e.symm _)
        rw [hes_ldiv, hes_ldiv]; exact η.ldiv_equiv hx hy)
  let shiftQ (s : ZMod 3) : Equiv.Perm (Quot alpha) :=
    { toFun := fun q ↦ e.symm ⟨(e q).fst, (e q).snd + s⟩
      invFun := fun q ↦ e.symm ⟨(e q).fst, (e q).snd - s⟩
      left_inv := fun q ↦ by
        apply e.injective
        simp only [e.apply_symm_apply, add_sub_cancel_right]
      right_inv := fun q ↦ by
        apply e.injective
        simp only [e.apply_symm_apply, sub_add_cancel] }
  have hsq0 : shiftQ 0 = 1 := by
    ext q; apply e.injective; simp only [shiftQ, Equiv.coe_fn_mk, add_zero, e.apply_symm_apply]
    rfl
  have hsqm : ∀ s₁ s₂, shiftQ s₁ * shiftQ s₂ = shiftQ (s₁ + s₂) := fun s₁ s₂ ↦ by
    ext q; apply e.injective
    simp only [Equiv.Perm.mul_apply, shiftQ, Equiv.coe_fn_mk, e.apply_symm_apply]
    ext; · rfl
    · ring
  have hsqi : ∀ s, (shiftQ s)⁻¹ = shiftQ (-s) := fun s ↦
    (mul_eq_one_iff_eq_inv.mp (by rw [hsqm, neg_add_cancel, hsq0])).symm
  have hconj : ∀ k : lmlt (Quot alpha),
      (∀ s, k.1 * shiftQ s * (k⁻¹).1 = shiftQ s) ∨
        (∀ s, k.1 * shiftQ s * (k⁻¹).1 = shiftQ (-s)) := fun k ↦ by
    induction k using lmlt_induction with
    | hgen z =>
      right; intro s; ext q; apply e.injective
      change e (z * shiftQ s (LeftQuasigroup.ldiv z q)) = e (shiftQ (-s) q)
      rw [e.map_mul]
      dsimp [shiftQ]
      rw [e.apply_symm_apply, he_ldiv]
      have h2 : (2 : ZMod 3) = -1 := rfl
      ext
      · simp only [CounterEx6.mul_fst, CounterEx6.ldiv_fst, e.apply_symm_apply]
      · simp only [CounterEx6.mul_snd, CounterEx6.ldiv_fst, CounterEx6.ldiv_snd,
          e.apply_symm_apply]
        rw [h2]; ring
    | hone => left; intro _; simp
    | hmul a b iha ihb =>
      have ha : ∀ s, (a * b).1 * shiftQ s * ((a * b)⁻¹).1 =
          a.1 * (b.1 * shiftQ s * (b⁻¹).1) * (a⁻¹).1 := fun _ ↦ by
        simp only [Subgroup.coe_mul, mul_inv_rev, mul_assoc]
      rcases iha with ha' | ha' <;> rcases ihb with hb' | hb'
      · left; intro s; rw [ha, hb', ha']
      · right; intro s; rw [ha, hb', ha']
      · right; intro s; rw [ha, hb', ha']
      · left; intro s; rw [ha, hb', ha', neg_neg]
    | hinv a iha =>
      have hc : ∀ s t, a.1 * shiftQ s * (a⁻¹).1 = shiftQ t →
          (a⁻¹).1 * shiftQ t * ((a⁻¹)⁻¹).1 = shiftQ s := fun s t h ↦ by
        have ha1 : (a⁻¹).1 * a.1 = 1 := by rw [← Subgroup.coe_mul, inv_mul_cancel]; rfl
        rw [inv_inv, ← h]
        calc (a⁻¹).1 * (a.1 * shiftQ s * (a⁻¹).1) * a.1
            = ((a⁻¹).1 * a.1) * shiftQ s * ((a⁻¹).1 * a.1) := by simp only [mul_assoc]
          _ = shiftQ s := by rw [ha1, one_mul, mul_one]
      rcases iha with ha' | ha'
      · left; intro s; exact hc s s (ha' s)
      · right; intro s; exact hc (-s) s (by simpa [neg_neg] using ha' (-s))
  have hmem_shift : ∀ h : lmlt (Quot alpha), h ∈ (disRelCon alphaProjQ).toSubgroup →
      ∃ s : ZMod 3, h.1 = shiftQ s := fun h hh ↦ by
    change h ∈ disRel alphaProjQ at hh
    rw [disRel_def] at hh
    induction hh using Subgroup.closure_induction with
    | mem _ hm =>
      rcases hm with ⟨k, a, b, hab, rfl⟩
      have hgen : (leftMulGen a * (leftMulGen b)⁻¹).1 = shiftQ ((e b).snd - (e a).snd) := by
        ext q; apply e.injective
        change e (a * LeftQuasigroup.ldiv b q) = _
        rw [e.map_mul, he_ldiv]
        have hf : (e a).fst = (e b).fst := hab
        have h2 : (2 : ZMod 3) = -1 := rfl
        ext
        · simp only [CounterEx6.mul_fst, CounterEx6.ldiv_fst, shiftQ, Equiv.coe_fn_mk,
            e.apply_symm_apply]
        · simp only [CounterEx6.mul_snd, CounterEx6.ldiv_fst, CounterEx6.ldiv_snd, shiftQ,
            Equiv.coe_fn_mk, e.apply_symm_apply, hf]
          rw [h2]; ring
      change ∃ s, k.1 * (leftMulGen a * (leftMulGen b)⁻¹).1 * (k⁻¹).1 = shiftQ s
      rw [hgen]
      rcases hconj k with hk | hk
      · exact ⟨_, hk _⟩
      · exact ⟨_, hk _⟩
    | one => exact ⟨0, hsq0.symm⟩
    | mul _ _ _ _ iha ihb =>
      obtain ⟨s₁, h₁⟩ := iha; obtain ⟨s₂, h₂⟩ := ihb
      exact ⟨s₁ + s₂, by rw [Subgroup.coe_mul, h₁, h₂, hsqm]⟩
    | inv _ _ iha =>
      obtain ⟨s, hs⟩ := iha
      exact ⟨-s, by rw [Subgroup.coe_inv, hs, hsqi]⟩
  have halpha_sub : ∀ hle : CounterEx6.alphaProj ≤ γ, False := fun hle ↦ by
    let p₁ := e.symm ⟨1, 0⟩
    let p₀ := e.symm ⟨0, 0⟩
    let g : lmlt (Quot alpha) := leftMulGen p₁ * (leftMulGen p₀)⁻¹
    have hg_up : g ∈ (disUpperCon alphaProjQ).toSubgroup := by
      refine ⟨leftMulGen_mul_inv_mem_disRel trivial, fun q ↦ ?_⟩
      change CounterEx6.alphaProj (e (p₁ * LeftQuasigroup.ldiv p₀ q)) (e q)
      rw [e.map_mul, he_ldiv]; simp only [p₁, p₀, e.apply_symm_apply]; rfl
    have hαη : alphaProjQ ≤ η := fun q₁ q₂ hq ↦ by
      have hg' := hle hq
      change η (e.symm (e q₁)) (e.symm (e q₂)) at hg'
      rwa [e.symm_apply_apply, e.symm_apply_apply] at hg'
    have hg_mem : g ∈ (disRelCon alphaProjQ).toSubgroup := by
      rw [← hη]; exact disUpperCon_mono hαη hg_up
    obtain ⟨s, hs⟩ := hmem_shift g hg_mem
    have hv0 : (e (g.1 (e.symm ⟨0, 0⟩))).snd = 1 := by
      change (e (p₁ * LeftQuasigroup.ldiv p₀ (e.symm ⟨0, 0⟩))).snd = 1
      rw [e.map_mul, he_ldiv]; simp only [p₁, p₀, e.apply_symm_apply]; decide
    have hv1 : (e (g.1 (e.symm ⟨1, 0⟩))).snd = 0 := by
      change (e (p₁ * LeftQuasigroup.ldiv p₀ (e.symm ⟨1, 0⟩))).snd = 0
      rw [e.map_mul, he_ldiv]; simp only [p₁, p₀, e.apply_symm_apply]; decide
    have hs0 : (e (g.1 (e.symm ⟨0, 0⟩))).snd = s := by
      rw [show g.1 = shiftQ s from hs]
      simp only [shiftQ, Equiv.coe_fn_mk, e.apply_symm_apply, zero_add]
    have hs1 : (e (g.1 (e.symm ⟨1, 0⟩))).snd = s := by
      rw [show g.1 = shiftQ s from hs]
      simp only [shiftQ, Equiv.coe_fn_mk, e.apply_symm_apply, zero_add]
    exact absurd (hv0.symm.trans (hs0.trans (hs1.symm.trans hv1))) (by decide)
  rcases CounterEx6.con_eq_bot_or_alphaProj_or_top γ with hbot | hproj | htop
  · have hη_bot : η = ⊥ := by
      ext q₁ q₂; rw [Congruence.bot_rel]
      refine ⟨fun h ↦ ?_, fun h ↦ h ▸ η.refl _⟩
      have hγ' : γ (e q₁) (e q₂) := by
        change η (e.symm (e q₁)) (e.symm (e q₂)); rwa [e.symm_apply_apply, e.symm_apply_apply]
      rw [hbot, Congruence.bot_rel] at hγ'
      exact e.injective hγ'
    rw [hη_bot, disUpperCon_bot] at hη
    let q₀ := e.symm ⟨0, 0⟩
    let q₁ := e.symm ⟨0, 1⟩
    have hq_rel : alphaProjQ q₀ q₁ := by
      change CounterEx6.alphaProj (e (e.symm ⟨0, 0⟩)) (e (e.symm ⟨0, 1⟩))
      rw [e.apply_symm_apply, e.apply_symm_apply]; rfl
    have hmem : leftMulGen q₀ * (leftMulGen q₁)⁻¹ ∈ (disRelCon alphaProjQ).toSubgroup :=
      leftMulGen_mul_inv_mem_disRel hq_rel
    rw [← hη, Admissible.toSubgroup_bot, Subgroup.mem_bot] at hmem
    have heq := congrArg (fun u : lmlt (Quot alpha) ↦ (e (u.1 q₀)).snd) hmem
    change (e (q₀ * LeftQuasigroup.ldiv q₁ q₀)).snd = (e q₀).snd at heq
    rw [e.map_mul, he_ldiv] at heq
    simp only [q₀, q₁, e.apply_symm_apply] at heq
    exact absurd heq (by decide)
  · exact halpha_sub (le_of_eq hproj.symm)
  · exact halpha_sub (htop ▸ le_top)

theorem nonvacuity :
    Nonempty CE18 ∧ Nontrivial CE18 ∧ Function.Surjective (disUpperCon (Q := CE18)) :=
  ⟨⟨⟨0, 0, 0⟩⟩, nontrivial, disUpperCon_surjective⟩

end CE18

/-- Disproof of the `"resp. onto"` claim at `Galois_3.tex:541`: surjectivity of `disUpperCon`
does not descend to quotients in general (`CE18` has surjective `disUpperCon`, whereas
`Quot CE18.alpha ≃* CounterEx6` does not). -/
theorem refuted_disUpperCon_onto_quot :
    ¬ (∀ (Q : Type) [LeftQuasigroup Q],
        Function.Surjective (disUpperCon (Q := Q)) →
        ∀ α : Con Q, Function.Surjective (disUpperCon (Q := Quot α))) := fun h ↦
  CE18.not_disUpperCon_surjective_quot_alpha (h CE18 CE18.disUpperCon_surjective CE18.alpha)

end DisUpperQuotientDescent

end Papers.arxiv_2311_14574
