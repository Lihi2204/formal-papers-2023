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

public import Papers.arxiv_2305_00722.SO3Diophantine

import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.Sylow

/-!
# Icosahedral Branch of Klein's Classification ($A_5$)

This module formalizes the $(r, s) = (0, 3)$ icosahedral case $(g_1, g_2, g_3) = (2, 3, 5)$ with
$|G| = 60$ from Section 5 of Emmanuel Breuillard's `arXiv:2305.00722`: proving simplicity of $G$,
showing $n_2(G) = 5$ via Sylow theory on the $3$ nontrivial involutions of a Sylow $2$-subgroup,
and embedding $G$ isomorphically onto `alternatingGroup (Fin 5)`.

## Source correspondence

- `main.tex` (`\label{sec5}`, lines 545–548):
  - `case_zero_three_icosahedral`: simplicity, $n_2 = 5$, and $G \simeq^* A_5$.
-/

public section

namespace Papers.arxiv_2305_00722

private lemma isSimpleGroup_of_order_sixty (G : Subgroup SO3) [Finite G]
    (hcard : Nat.card G = 60) (x₁ x₂ x₃ : axisSet G)
    (hx₁_card : Nat.card (axisFixSubgroup G x₁.1) = 2)
    (hx₂_card : Nat.card (axisFixSubgroup G x₂.1) = 3)
    (hx₃_card : Nat.card (axisFixSubgroup G x₃.1) = 5)
    (horb₁_card : Nat.card (MulAction.orbit G x₁) = 15)
    (horb₂_card : Nat.card (MulAction.orbit G x₂) = 10)
    (horb₃_card : Nat.card (MulAction.orbit G x₃) = 6)
    (horb_cover : ∀ y : axisSet G,
      y ∈ MulAction.orbit G x₁ ∨ y ∈ MulAction.orbit G x₂ ∨ y ∈ MulAction.orbit G x₃) :
    IsSimpleGroup G := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  refine ⟨fun N hN => ?_⟩; by_cases hbot : N = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨u₀, hu₀_ne1⟩ := N.ne_bot_iff_exists_ne_one.mp hbot
    let g₀ : G := u₀.1; have hg₀_mem : g₀ ∈ N := u₀.2
    have hg₀_ne1 : g₀ ≠ 1 := fun h => hu₀_ne1 (Subtype.ext h)
    have hex_orbit_set : ∀ {x : axisSet G} {p k : ℕ}, Nat.Prime p →
        Nat.card (axisFixSubgroup G x.1) = p → Nat.card (MulAction.orbit G x) = k →
        (∃ (g : G) (hg1 : (g : SO3) ≠ 1), g ∈ N ∧
          (⟨rotationAxis hg1, mem_axisSet_iff.mpr ⟨g, hg1, rfl⟩⟩ : axisSet G) ∈
            MulAction.orbit G x) →
        ∃ S : Finset G, S.card = k * (p - 1) ∧ ∀ u ∈ S, u ∈ N ∧ u ≠ 1 ∧ orderOf u = p := by
      rintro x p k hp_prime hp hk ⟨g, hg1, hgN, hy_orb⟩
      have hfix_le_N : ∀ y : MulAction.orbit G x, axisFixSubgroup G y.1.1 ≤ N := fun y => by
        obtain ⟨h₁, hh₁⟩ := MulAction.mem_orbit_iff.mp hy_orb
        obtain ⟨h₂, hh₂⟩ := MulAction.mem_orbit_iff.mp y.2
        let h : G := h₂ * h₁⁻¹
        have hh_ax : (h : SO3) • rotationAxis hg1 = y.1.1 := by
          have h1 : (h₁⁻¹ : SO3) • rotationAxis hg1 = x.1 :=
            inv_smul_eq_iff.mpr (congr_arg Subtype.val hh₁).symm
          change ((h₂ : SO3) * (h₁⁻¹ : SO3)) • rotationAxis hg1 = y.1.1
          rw [mul_smul, h1]; exact congr_arg Subtype.val hh₂
        let conj_g : G := h * g * h⁻¹
        have hconj_N : conj_g ∈ N := hN.conj_mem g hgN h
        have hconj_ne1 : (conj_g : SO3) ≠ 1 := conj_ne_one (h : SO3) hg1
        have hconj_fix : conj_g ∈ axisFixSubgroup G y.1.1 := by
          rw [← hh_ax]
          exact conj_mem_axisFixSubgroup
            (mem_axisFixSubgroup_iff.mpr fun v hv => (mem_rotationAxis_iff hg1 v).mp hv) h
        have hax_eq : rotationAxis hconj_ne1 = y.1.1 := eq_of_mem_axisFixSubgroup_of_ne_one
          hconj_ne1
          (mem_axisFixSubgroup_iff.mpr fun v hv => (mem_rotationAxis_iff hconj_ne1 v).mp hv)
          hconj_fix
        have hy_card : Nat.card (axisFixSubgroup G y.1.1) = p :=
          (card_axisFixSubgroup_of_mem_orbit y.2).trans hp
        have hzp_top : Subgroup.zpowers (⟨conj_g, hconj_fix⟩ : axisFixSubgroup G y.1.1) = ⊤ := by
          apply Subgroup.eq_top_of_card_eq; rw [Nat.card_zpowers, Subgroup.orderOf_mk, hy_card]
          have hdvd := orderOf_dvd_card_axisFixSubgroup hconj_ne1
          rw [hax_eq, hy_card] at hdvd
          exact orderOf_eq_prime_of_pow_eq_one hp_prime (orderOf_dvd_iff_pow_eq_one.mp hdvd)
            (fun h1 => hconj_ne1 (congr_arg Subtype.val h1))
        intro u hu
        have hmem_zp : (⟨u, hu⟩ : axisFixSubgroup G y.1.1) ∈
            Subgroup.zpowers (⟨conj_g, hconj_fix⟩ : axisFixSubgroup G y.1.1) := by
          rw [hzp_top]; trivial
        obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hmem_zp
        have hgn : conj_g ^ n = u := by simpa using congr_arg Subtype.val hn
        exact hgn ▸ N.zpow_mem hconj_N n
      have : Fintype (MulAction.orbit G x) := Fintype.ofFinite _
      let fib : MulAction.orbit G x → Finset G := fun y =>
        Finset.univ.filter (fun u : G => u ≠ 1 ∧ u ∈ axisFixSubgroup G y.1.1)
      have hdisj_fib : ∀ y z : MulAction.orbit G x, y ≠ z → Disjoint (fib y) (fib z) :=
        fun y z hyz => Finset.disjoint_left.mpr fun u huy huz => by
          simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at huy huz
          exact hyz (Subtype.ext (Subtype.ext (eq_of_mem_axisFixSubgroup_of_ne_one
            (fun h => huy.1 (Subtype.ext h)) huy.2 huz.2)))
      refine ⟨(Finset.univ : Finset (MulAction.orbit G x)).biUnion fib, ?_, ?_⟩
      · rw [Finset.card_biUnion (fun y _ z _ hyz => hdisj_fib y z hyz)]
        have hfib_card : ∀ y : MulAction.orbit G x, (fib y).card = p - 1 := fun y => by
          have : Fintype (axisFixSubgroup G y.1.1) := Fintype.ofFinite _
          have hbij : (fib y).card = (Finset.univ.erase (1 : axisFixSubgroup G y.1.1)).card :=
            Finset.card_bij (fun u hu => ⟨u, (Finset.mem_filter.mp hu).2.2⟩)
              (fun u hu => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_filter.mp hu).2.1
                (congr_arg Subtype.val h), Finset.mem_univ _⟩)
              (fun _ _ _ _ h => congr_arg Subtype.val h)
              (fun u hu => ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                fun h => (Finset.mem_erase.mp hu).1 (Subtype.ext h), u.2⟩, rfl⟩)
          rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            ← Nat.card_eq_fintype_card, (card_axisFixSubgroup_of_mem_orbit y.2).trans hp]
        simp [hfib_card, Finset.card_univ, ← Nat.card_eq_fintype_card, hk]
      · intro u hu; rcases Finset.mem_biUnion.mp hu with ⟨y, _, huy⟩
        simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at huy
        refine ⟨hfix_le_N y huy.2, huy.1, ?_⟩
        have hy_card : Nat.card (axisFixSubgroup G y.1.1) = p :=
          (card_axisFixSubgroup_of_mem_orbit y.2).trans hp
        have hdvd : orderOf u ∣ p := by
          rw [← hy_card, ← Subgroup.orderOf_mk u huy.2]
          exact orderOf_dvd_natCard (⟨u, huy.2⟩ : axisFixSubgroup G y.1.1)
        exact orderOf_eq_prime_of_pow_eq_one hp_prime (orderOf_dvd_iff_pow_eq_one.mp hdvd) huy.1
    have hcard_N_ge : ∀ S : Finset G, (∀ u ∈ S, u ∈ N ∧ u ≠ 1) → S.card + 1 ≤ Nat.card N :=
      fun S hS => by
        have : Fintype N := Fintype.ofFinite N; rw [Nat.card_eq_fintype_card]
        have hposN : 0 < Fintype.card N := Fintype.card_pos
        let f : S → ↥(Finset.univ.erase (1 : N)) := fun u =>
          ⟨⟨u.1, (hS u.1 u.2).1⟩, Finset.mem_erase.mpr
            ⟨fun h => (hS u.1 u.2).2 (congr_arg Subtype.val h), Finset.mem_univ _⟩⟩
        have hf : Function.Injective f := fun _ _ hab =>
          Subtype.ext (Subtype.mk.inj (Subtype.mk.inj hab))
        have hle := Fintype.card_le_of_injective f hf
        rw [Fintype.card_coe, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ] at hle
        omega
    have h5_set : ∀ {u : N}, orderOf u = 5 →
        ∃ S₅ : Finset G, S₅.card = 24 ∧ ∀ w ∈ S₅, w ∈ N ∧ w ≠ 1 ∧ orderOf w = 5 :=
      fun {u} hu5 => by
        have hu1' : (u.1 : SO3) ≠ 1 := fun h => by
          have : u = 1 := Subtype.ext (Subtype.ext h); rw [this, orderOf_one] at hu5; omega
        have hu_ord : orderOf u.1 = 5 := by rw [← Subgroup.orderOf_mk _ u.2]; exact hu5
        have hdvd5 : 5 ∣ Nat.card (axisFixSubgroup G (rotationAxis hu1')) :=
          hu_ord ▸ orderOf_dvd_card_axisFixSubgroup hu1'
        have horb5 : (⟨rotationAxis hu1', mem_axisSet_iff.mpr ⟨u.1, hu1', rfl⟩⟩ : axisSet G) ∈
            MulAction.orbit G x₃ := by
          rcases horb_cover ⟨rotationAxis hu1', mem_axisSet_iff.mpr ⟨u.1, hu1', rfl⟩⟩ with
            h1 | h2 | h3
          · have hc := (card_axisFixSubgroup_of_mem_orbit h1).trans hx₁_card
            rw [hc] at hdvd5; omega
          · have hc := (card_axisFixSubgroup_of_mem_orbit h2).trans hx₂_card
            rw [hc] at hdvd5; omega
          · exact h3
        obtain ⟨S₅, hS₅_card, hS₅⟩ := hex_orbit_set Nat.prime_five hx₃_card horb₃_card
          ⟨u.1, hu1', u.2, horb5⟩
        exact ⟨S₅, by simpa using hS₅_card, hS₅⟩
    have hN_ge16 : 16 ≤ Nat.card N := by
      have hg1' : (g₀ : SO3) ≠ 1 := fun h => hg₀_ne1 (Subtype.ext h)
      let y₀ : axisSet G := ⟨rotationAxis hg1', mem_axisSet_iff.mpr ⟨g₀, hg1', rfl⟩⟩
      have hexS : ∃ S : Finset G, 15 ≤ S.card ∧ ∀ w ∈ S, w ∈ N ∧ w ≠ 1 := by
        rcases horb_cover y₀ with h1 | h2 | h3
        · obtain ⟨S, hc, hS⟩ := hex_orbit_set Nat.prime_two hx₁_card horb₁_card
            ⟨g₀, hg1', hg₀_mem, h1⟩
          exact ⟨S, by omega, fun w hw => ⟨(hS w hw).1, (hS w hw).2.1⟩⟩
        · obtain ⟨S, hc, hS⟩ := hex_orbit_set Nat.prime_three hx₂_card horb₂_card
            ⟨g₀, hg1', hg₀_mem, h2⟩
          exact ⟨S, by omega, fun w hw => ⟨(hS w hw).1, (hS w hw).2.1⟩⟩
        · obtain ⟨S, hc, hS⟩ := hex_orbit_set Nat.prime_five hx₃_card horb₃_card
            ⟨g₀, hg1', hg₀_mem, h3⟩
          exact ⟨S, by omega, fun w hw => ⟨(hS w hw).1, (hS w hw).2.1⟩⟩
      obtain ⟨S, hc, hS⟩ := hexS; have := hcard_N_ge S hS; omega
    have hN_dvd60 : Nat.card N ∣ 60 := hcard ▸ Subgroup.card_subgroup_dvd_card N
    have hN_cases : Nat.card N = 20 ∨ Nat.card N = 30 ∨ Nat.card N = 60 := by
      have hle := Nat.le_of_dvd (by norm_num) hN_dvd60
      interval_cases Nat.card N <;> simp at hN_dvd60 ⊢
    rcases hN_cases with h20 | h30 | h60
    · have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
      obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := N) 5 (by omega)
      obtain ⟨S₅, _, hS₅⟩ := h5_set hu
      have := hcard_N_ge S₅ (fun w hw => ⟨(hS₅ w hw).1, (hS₅ w hw).2.1⟩); omega
    · have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := N) 5 (by omega)
      obtain ⟨S₅, hS₅_card, hS₅⟩ := h5_set hu
      obtain ⟨v, hv⟩ := exists_prime_orderOf_dvd_card' (G := N) 3 (by omega)
      have hv1' : (v.1 : SO3) ≠ 1 := fun h => by
        have : v = 1 := Subtype.ext (Subtype.ext h); rw [this, orderOf_one] at hv; omega
      have hv_ord : orderOf v.1 = 3 := by rw [← Subgroup.orderOf_mk _ v.2]; exact hv
      have hdvd3 : 3 ∣ Nat.card (axisFixSubgroup G (rotationAxis hv1')) := by
        have h := orderOf_dvd_card_axisFixSubgroup hv1'
        rwa [hv_ord] at h
      have horb3 : (⟨rotationAxis hv1', mem_axisSet_iff.mpr ⟨v.1, hv1', rfl⟩⟩ : axisSet G) ∈
          MulAction.orbit G x₂ := by
        rcases horb_cover ⟨rotationAxis hv1', mem_axisSet_iff.mpr ⟨v.1, hv1', rfl⟩⟩ with
          h1 | h2 | h3
        · have hc := (card_axisFixSubgroup_of_mem_orbit h1).trans hx₁_card; rw [hc] at hdvd3; omega
        · exact h2
        · have hc := (card_axisFixSubgroup_of_mem_orbit h3).trans hx₃_card; rw [hc] at hdvd3; omega
      obtain ⟨S₃, hS₃_card, hS₃⟩ := hex_orbit_set Nat.prime_three hx₂_card horb₂_card
        ⟨v.1, hv1', v.2, horb3⟩
      have hdisj : Disjoint S₃ S₅ := Finset.disjoint_left.mpr fun w hw3 hw5 => by
        have h3 := (hS₃ w hw3).2.2; have h5 := (hS₅ w hw5).2.2; omega
      have hle := hcard_N_ge (S₃ ∪ S₅) fun w hw => by
        rcases Finset.mem_union.mp hw with hw3 | hw5
        · exact ⟨(hS₃ w hw3).1, (hS₃ w hw3).2.1⟩
        · exact ⟨(hS₅ w hw5).1, (hS₅ w hw5).2.1⟩
      rw [Finset.card_union_of_disjoint hdisj, hS₃_card, hS₅_card] at hle; omega
    · exact Subgroup.eq_top_of_card_eq N (h60.trans hcard.symm)

private lemma sylow_two_card_eq_five_of_icosahedral (G : Subgroup SO3) [Finite G]
    (hcard : Nat.card G = 60) (x₁ x₂ x₃ : axisSet G)
    (hx₁_idx : (axisFixSubgroup G x₁.1).relIndex (axisStabilizer G x₁.1) = 2)
    (hx₁_card : Nat.card (axisFixSubgroup G x₁.1) = 2)
    (hx₂_card : Nat.card (axisFixSubgroup G x₂.1) = 3)
    (hx₃_card : Nat.card (axisFixSubgroup G x₃.1) = 5)
    (horb_cover : ∀ y : axisSet G,
      y ∈ MulAction.orbit G x₁ ∨ y ∈ MulAction.orbit G x₂ ∨ y ∈ MulAction.orbit G x₃) :
    Nat.card (Sylow 2 G) = 5 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hno_ord4 : ∀ g : G, orderOf g ≠ 4 := fun g h4 => by
    have hg1 : (g : SO3) ≠ 1 := fun h => by
      have : g = 1 := Subtype.ext h; rw [this, orderOf_one] at h4; omega
    let y : axisSet G := ⟨rotationAxis hg1, mem_axisSet_iff.mpr ⟨g, hg1, rfl⟩⟩
    have hdvd : 4 ∣ Nat.card (axisFixSubgroup G y.1) :=
      h4 ▸ orderOf_dvd_card_axisFixSubgroup hg1
    rcases horb_cover y with h1 | h2 | h3
    · have hc := (card_axisFixSubgroup_of_mem_orbit h1).trans hx₁_card; rw [hc] at hdvd; omega
    · have hc := (card_axisFixSubgroup_of_mem_orbit h2).trans hx₂_card; rw [hc] at hdvd; omega
    · have hc := (card_axisFixSubgroup_of_mem_orbit h3).trans hx₃_card; rw [hc] at hdvd; omega
  have hP_card : ∀ P : Sylow 2 G, Nat.card P = 4 := fun P => by
    obtain ⟨k, hk⟩ := P.isPGroup.exists_card_eq
    have hmul := (P : Subgroup G).card_mul_index; rw [hk, hcard] at hmul
    have hnot2 : ¬ 2 ∣ (P : Subgroup G).index := P.not_dvd_index
    have hk_le : k ≤ 2 := by
      by_contra hgt
      have : 8 ∣ 60 := dvd_trans (Nat.pow_dvd_pow 2 (show 3 ≤ k by omega)) ⟨_, hmul.symm⟩; omega
    interval_cases k <;> simp_all; omega
  have hP_sq : ∀ (P : Sylow 2 G) (g : G), g ∈ (P : Subgroup G) → g ^ 2 = 1 := fun P g hg => by
    have hdvd4 : orderOf g ∣ 4 := by
      rw [← Subgroup.orderOf_mk g hg, ← hP_card P]; exact orderOf_dvd_natCard _
    have hne4 := hno_ord4 g; have hle4 := Nat.le_of_dvd (by norm_num) hdvd4
    have hdvd2 : orderOf g ∣ 2 := by interval_cases (orderOf g) <;> omega
    exact orderOf_dvd_iff_pow_eq_one.mp hdvd2
  let P₀ : Sylow 2 G := Classical.arbitrary _
  have hfinP₀ : Fintype ↥(P₀ : Subgroup G) := Fintype.ofFinite _
  obtain ⟨a₀, ha₀_ne1⟩ : ∃ a₀ : ↥(P₀ : Subgroup G), a₀ ≠ 1 :=
    (@Fintype.one_lt_card_iff_nontrivial _ hfinP₀).mp
      (by rw [← Nat.card_eq_fintype_card, hP_card P₀]; norm_num) |> fun h => @exists_ne _ h 1
  obtain ⟨b₀, hb₀_ne1, hb₀_nea⟩ : ∃ b₀ : ↥(P₀ : Subgroup G), b₀ ≠ 1 ∧ b₀ ≠ a₀ := by
    by_contra hall; push Not at hall
    have hle := Finset.card_le_card (show (Finset.univ : Finset ↥(P₀ : Subgroup G)) ⊆ {1, a₀} from
      fun x _ => by
        by_cases hx1 : x = 1
        · simp [hx1]
        · simp [hall x hx1])
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hP_card P₀] at hle
    have hle2 : ({1, a₀} : Finset ↥(P₀ : Subgroup G)).card ≤ 2 := Finset.card_le_two; omega
  let c₀ : ↥(P₀ : Subgroup G) := a₀ * b₀
  have ha₀_sq : a₀ * a₀ = 1 := Subtype.ext (by simpa [sq] using hP_sq P₀ a₀.1 a₀.2)
  have hc₀_ne1 : c₀ ≠ 1 := fun h1 => hb₀_nea (by
    calc b₀ = (a₀ * a₀) * b₀ := by rw [ha₀_sq, one_mul]
      _ = a₀ * c₀ := by simp [c₀, mul_assoc]
      _ = a₀ := by rw [h1, mul_one])
  have hc₀_nea : c₀ ≠ a₀ := fun h1 => hb₀_ne1 (mul_left_cancel (h1.trans (mul_one a₀).symm))
  have hc₀_neb : c₀ ≠ b₀ := fun h1 => ha₀_ne1 (mul_right_cancel (h1.trans (one_mul b₀).symm))
  have ha₁ : (a₀.1 : SO3) ≠ 1 := fun h => ha₀_ne1 (Subtype.ext (Subtype.ext h))
  have hb₁ : (b₀.1 : SO3) ≠ 1 := fun h => hb₀_ne1 (Subtype.ext (Subtype.ext h))
  have hc₁ : (c₀.1 : SO3) ≠ 1 := fun h => hc₀_ne1 (Subtype.ext (Subtype.ext h))
  let ya := rotationAxis ha₁; let yb := rotationAxis hb₁; let yc := rotationAxis hc₁
  have hP_ord2 : ∀ (u : ↥(P₀ : Subgroup G)) (hu : (u.1 : SO3) ≠ 1), orderOf u.1 = 2 :=
    fun u hu => orderOf_eq_prime_of_pow_eq_one Nat.prime_two (hP_sq P₀ u.1 u.2)
      (fun h1 => hu (congr_arg Subtype.val h1))
  have horb_of_ord2 : ∀ {u : G} (hu : (u : SO3) ≠ 1), orderOf u = 2 →
      (⟨rotationAxis hu, mem_axisSet_iff.mpr ⟨u, hu, rfl⟩⟩ : axisSet G) ∈
        MulAction.orbit G x₁ := by
    intro u hu h2
    have hdvd : 2 ∣ Nat.card (axisFixSubgroup G (rotationAxis hu)) :=
      h2 ▸ orderOf_dvd_card_axisFixSubgroup hu
    rcases horb_cover ⟨rotationAxis hu, mem_axisSet_iff.mpr ⟨u, hu, rfl⟩⟩ with h1 | h2' | h3
    · exact h1
    · have hc := (card_axisFixSubgroup_of_mem_orbit h2').trans hx₂_card; rw [hc] at hdvd; omega
    · have hc := (card_axisFixSubgroup_of_mem_orbit h3).trans hx₃_card; rw [hc] at hdvd; omega
  have hy_distinct : ya ≠ yb ∧ ya ≠ yc ∧ yb ≠ yc := by
    have haxis_eq : ∀ u w : ↥(P₀ : Subgroup G), (hu : (u.1 : SO3) ≠ 1) →
        (hw : (w.1 : SO3) ≠ 1) → rotationAxis hu = rotationAxis hw → u = w :=
      fun u w hu hw hax => by
        have hy_card : Nat.card (axisFixSubgroup G (rotationAxis hu)) = 2 :=
          (card_axisFixSubgroup_of_mem_orbit (horb_of_ord2 hu (hP_ord2 u hu))).trans hx₁_card
        let u' : axisFixSubgroup G (rotationAxis hu) :=
          ⟨u.1, mem_axisFixSubgroup_iff.mpr fun v hv => (mem_rotationAxis_iff hu v).mp hv⟩
        let w' : axisFixSubgroup G (rotationAxis hu) :=
          ⟨w.1, mem_axisFixSubgroup_iff.mpr fun v hv => (mem_rotationAxis_iff hw v).mp (hax ▸ hv)⟩
        have huw' : u' = w' := eq_of_nat_card_eq_two hy_card (e := 1) (u := u') (w := w')
          (fun h1 => hu (congr_arg Subtype.val (congr_arg Subtype.val h1)))
          (fun h1 => hw (congr_arg Subtype.val (congr_arg Subtype.val h1)))
        have huw1 : u.1 = w.1 :=
          congr_arg (fun z : axisFixSubgroup G (rotationAxis hu) => z.1) huw'
        exact Subtype.ext huw1
    exact ⟨fun h => hb₀_nea (haxis_eq a₀ b₀ ha₁ hb₁ h).symm,
           fun h => hc₀_nea (haxis_eq a₀ c₀ ha₁ hc₁ h).symm,
           fun h => hc₀_neb (haxis_eq b₀ c₀ hb₁ hc₁ h).symm⟩
  let N₀ := Subgroup.normalizer ((P₀ : Subgroup G) : Set G)
  have hN₀_dvd_24 : Nat.card N₀ ∣ 24 := by
    let Y : Finset RotationAxis := {ya, yb, yc}
    have hY_card : Y.card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hy_distinct.2.2]
      · simp [hy_distinct.1, hy_distinct.2.1]
    have hN₀_act : ∀ (g : N₀) (y : Y), (g.1 : SO3) • y.1 ∈ Y := by
      rintro ⟨g, hg⟩ ⟨y, hy⟩
      have hmemP : ∀ (u : ↥(P₀ : Subgroup G)) (hu : (u.1 : SO3) ≠ 1),
          (g : SO3) • rotationAxis hu ∈ Y := by
        intro u hu
        have hconj_in := (Subgroup.mem_normalizer_iff.mp hg u.1).mp u.2
        have hconj_ne1 : ((g * u.1 * g⁻¹ : G) : SO3) ≠ 1 := conj_ne_one (g : SO3) hu
        rw [← rotationAxis_conj (g : SO3) hu]
        rcases mem_four_of_nat_card_eq_four (hP_card P₀) ha₀_ne1 hb₀_ne1 hc₀_ne1
            hb₀_nea.symm hc₀_nea.symm hc₀_neb.symm ⟨g * u.1 * g⁻¹, hconj_in⟩ with
          h1 | ha | hb | hc
        · exact absurd (congr_arg Subtype.val (congr_arg Subtype.val h1)) hconj_ne1
        · rw [← eq_rotationAxis_of_fixed hconj_ne1 fun v hv => by
            rw [congr_arg Subtype.val (congr_arg Subtype.val ha)]
            exact (mem_rotationAxis_iff ha₁ v).mp hv]
          simp only [Y, Finset.mem_insert, Finset.mem_singleton]; exact Or.inl rfl
        · rw [← eq_rotationAxis_of_fixed hconj_ne1 fun v hv => by
            rw [congr_arg Subtype.val (congr_arg Subtype.val hb)]
            exact (mem_rotationAxis_iff hb₁ v).mp hv]
          simp only [Y, Finset.mem_insert, Finset.mem_singleton]; exact Or.inr (Or.inl rfl)
        · rw [← eq_rotationAxis_of_fixed hconj_ne1 fun v hv => by
            rw [congr_arg Subtype.val (congr_arg Subtype.val hc)]
            exact (mem_rotationAxis_iff hc₁ v).mp hv]
          simp only [Y, Finset.mem_insert, Finset.mem_singleton]; exact Or.inr (Or.inr rfl)
      simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;>
        [exact hmemP a₀ ha₁; exact hmemP b₀ hb₁; exact hmemP c₀ hc₁]
    let actY : MulAction N₀ Y :=
      { smul := fun g y => ⟨(g.1 : SO3) • y.1, hN₀_act g y⟩
        one_smul := fun y => Subtype.ext (one_smul SO3 y.1)
        mul_smul := fun g h y => Subtype.ext (mul_smul (g.1 : SO3) (h.1 : SO3) y.1) }
    let ψY : N₀ →* Equiv.Perm Y := @MulAction.toPermHom N₀ Y _ actY
    have hkerY_sq : ∀ g ∈ ψY.ker, g.1 ^ 2 = 1 := fun g hg => by
      by_contra hg2; have hg2' : ((g.1 ^ 2 : G) : SO3) ≠ 1 := fun h => hg2 (Subtype.ext h)
      have hfixY : ∀ y : Y, g.1 ^ 2 ∈ axisFixSubgroup G y.1 := fun y => by
        have hperm := Equiv.ext_iff.mp hg y
        simp only [ψY, MulAction.toPermHom_apply, Equiv.Perm.coe_one, id_eq,
          Subtype.ext_iff] at hperm
        exact sq_mem_axisFixSubgroup_of_mem_axisStabilizer hperm
      exact hy_distinct.1 (eq_of_mem_axisFixSubgroup_of_ne_one hg2'
        (hfixY ⟨ya, by simp [Y]⟩) (hfixY ⟨yb, by simp [Y]⟩))
    have hmul := ψY.ker.card_mul_index
    rw [Subgroup.index_eq_card,
      Nat.card_congr (QuotientGroup.quotientKerEquivRange ψY).toEquiv] at hmul
    have hrng_dvd6 : Nat.card ψY.range ∣ 6 := by
      have hperm_card : Nat.card (Equiv.Perm Y) = 6 := by
        rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_coe, hY_card]; decide
      rw [← hperm_card]; exact Subgroup.card_subgroup_dvd_card _
    rw [← hmul]
    exact mul_dvd_mul (isPGroup_two_card_dvd ψY.ker (fun g hg => Subtype.ext (hkerY_sq g hg))
      (n := 2) ((Subgroup.card_subgroup_dvd_card N₀).trans (by rw [hcard]; norm_num))) hrng_dvd6
  have hn₂_dvd15 : Nat.card (Sylow 2 G) ∣ 15 := by
    have hdvd := Sylow.card_dvd_index P₀
    have hmul := (P₀ : Subgroup G).card_mul_index; rw [hP_card P₀, hcard] at hmul
    have hidx : (P₀ : Subgroup G).index = 15 := by omega
    rwa [hidx] at hdvd
  have hn₂_eq_idx : Nat.card (Sylow 2 G) = N₀.index := Sylow.card_eq_index_normalizer P₀
  have hfive_dvd_n₂ : 5 ∣ Nat.card (Sylow 2 G) := by
    have hmul := N₀.card_mul_index; rw [← hn₂_eq_idx, hcard] at hmul
    obtain ⟨k, hk⟩ := hN₀_dvd_24
    have h5 : 5 ∣ 24 * Nat.card (Sylow 2 G) := ⟨12 * k, by nlinarith⟩
    exact ((Nat.Prime.dvd_mul Nat.prime_five).mp h5).resolve_left (by norm_num)
  have hle := Nat.le_of_dvd (by norm_num) hn₂_dvd15; obtain ⟨k, hk⟩ := hfive_dvd_n₂
  have hk3 : k ≤ 3 := by nlinarith
  have hn5_15 : Nat.card (Sylow 2 G) = 5 ∨ Nat.card (Sylow 2 G) = 15 := by
    rw [hk] at hn₂_dvd15 ⊢; interval_cases k <;> norm_num at hn₂_dvd15 <;> norm_num
  refine hn5_15.resolve_right fun hn15 => ?_
  have hN₀_card4 : Nat.card N₀ = 4 := by
    have hmul := N₀.card_mul_index; rw [← hn₂_eq_idx, hn15, hcard] at hmul; omega
  have hN₀_eq_P₀ : N₀ = (P₀ : Subgroup G) :=
    (subgroup_eq_of_le_of_card_eq Subgroup.le_normalizer (by rw [hN₀_card4, hP_card P₀])).symm
  have hP_comm : ∀ (u w : G), u ∈ (P₀ : Subgroup G) → w ∈ (P₀ : Subgroup G) → u * w = w * u :=
    fun u w hu hw => by
      have hinv : ∀ x ∈ (P₀ : Subgroup G), x⁻¹ = x := fun x hx =>
        inv_eq_of_mul_eq_one_right (by simpa [sq] using hP_sq P₀ x hx)
      rw [← hinv (u * w) ((P₀ : Subgroup G).mul_mem hu hw), mul_inv_rev, hinv u hu, hinv w hw]
  have horb_b := horb_of_ord2 hb₁ (hP_ord2 b₀ hb₁)
  obtain ⟨g, _, hg_conj_a⟩ := exists_conj_eq_of_orbit_two hx₁_card ha₁ hb₁
    (horb_of_ord2 ha₁ (hP_ord2 a₀ ha₁)) horb_b
  obtain ⟨g₂, hg₂⟩ := MulAction.mem_orbit_iff.mp horb_b
  have hgb_stab : g * b₀.1 * g⁻¹ ∈ axisStabilizer G yb := by
    rw [mem_axisStabilizer_iff]; dsimp only [yb]
    rw [← rotationAxis_conj ((g * b₀.1 * g⁻¹ : G) : SO3) hb₁]; congr 1
    have hcomm : (g * b₀.1 * g⁻¹) * b₀.1 = b₀.1 * (g * b₀.1 * g⁻¹) := by
      calc (g * b₀.1 * g⁻¹) * b₀.1 = (g * b₀.1 * g⁻¹) * (g * a₀.1 * g⁻¹) := by rw [hg_conj_a]
        _ = g * (b₀.1 * a₀.1) * g⁻¹ := by group
        _ = g * (a₀.1 * b₀.1) * g⁻¹ := by rw [hP_comm b₀.1 a₀.1 b₀.2 a₀.2]
        _ = (g * a₀.1 * g⁻¹) * (g * b₀.1 * g⁻¹) := by group
        _ = b₀.1 * (g * b₀.1 * g⁻¹) := by rw [hg_conj_a]
    rw [← Subgroup.coe_inv, ← Subgroup.coe_mul, ← Subgroup.coe_mul]
    exact congr_arg (fun z : G => (z : SO3)) (by rw [hcomm, mul_inv_cancel_right])
  have hyb_eq : (g₂ : SO3) • x₁.1 = yb := congr_arg Subtype.val hg₂
  have hstab_eq_P₀ : axisStabilizer G yb = (P₀ : Subgroup G) :=
    (subgroup_eq_of_le_of_card_eq
      (fun u hu => by
        rw [mem_axisStabilizer_iff]; dsimp only [yb]
        rw [← rotationAxis_conj (u : SO3) hb₁]; congr 1
        have hcu := hP_comm u b₀.1 hu b₀.2
        rw [← Subgroup.coe_inv, ← Subgroup.coe_mul, ← Subgroup.coe_mul]
        exact congr_arg (fun z : G => (z : SO3)) (by rw [hcu, mul_inv_cancel_right]))
      (by rw [hP_card P₀, ← hyb_eq, card_axisStabilizer_smul_aux G g₂ x₁.1,
            card_axisStabilizer_eq_of_relIndex hx₁_idx, hx₁_card])).symm
  have hgb_in_P₀ : g * b₀.1 * g⁻¹ ∈ (P₀ : Subgroup G) :=
    (SetLike.ext_iff.mp hstab_eq_P₀ _).mp hgb_stab
  have hga_in_P₀ : g * a₀.1 * g⁻¹ ∈ (P₀ : Subgroup G) := hg_conj_a ▸ b₀.2
  have hconj_in_P₀ : ∀ w : ↥(P₀ : Subgroup G), g * w.1 * g⁻¹ ∈ (P₀ : Subgroup G) := fun w => by
    rcases mem_four_of_nat_card_eq_four (hP_card P₀) ha₀_ne1 hb₀_ne1 hc₀_ne1
        hb₀_nea.symm hc₀_nea.symm hc₀_neb.symm w with rfl | rfl | rfl | rfl
    · simp
    · exact hga_in_P₀
    · exact hgb_in_P₀
    · have hc_eq : g * c₀.1 * g⁻¹ = (g * a₀.1 * g⁻¹) * (g * b₀.1 * g⁻¹) := by
        change g * (a₀.1 * b₀.1) * g⁻¹ = _; group
      rw [hc_eq]; exact (P₀ : Subgroup G).mul_mem hga_in_P₀ hgb_in_P₀
  have hg_in_N₀ : g ∈ N₀ := Subgroup.mem_normalizer_iff.mpr fun u =>
    ⟨fun hu => hconj_in_P₀ ⟨u, hu⟩, fun hconj => by
      let f : ↥(P₀ : Subgroup G) → ↥(P₀ : Subgroup G) := fun w => ⟨g * w.1 * g⁻¹, hconj_in_P₀ w⟩
      have hinj : Function.Injective f := fun w₁ w₂ heq => Subtype.ext (by
        have h1' : g * w₁.1 * g⁻¹ = g * w₂.1 * g⁻¹ :=
          congr_arg (fun z : ↥(P₀ : Subgroup G) => z.1) heq
        calc w₁.1 = g⁻¹ * (g * w₁.1 * g⁻¹) * g := by group
          _ = w₂.1 := by rw [h1']; group)
      obtain ⟨w, hw⟩ := (Finite.injective_iff_bijective.mp hinj).2 ⟨g * u * g⁻¹, hconj⟩
      have hw' : g * w.1 * g⁻¹ = g * u * g⁻¹ :=
        congr_arg (fun z : ↥(P₀ : Subgroup G) => z.1) hw
      have huw : u = w.1 := by
        calc u = g⁻¹ * (g * u * g⁻¹) * g := by group
          _ = g⁻¹ * (g * w.1 * g⁻¹) * g := by rw [← hw']
          _ = w.1 := by group
      exact huw ▸ w.2⟩
  have hg_in_P₀ : g ∈ (P₀ : Subgroup G) := hN₀_eq_P₀ ▸ hg_in_N₀
  exact hb₀_nea (Subtype.ext (by
    calc b₀.1 = (g * a₀.1) * g⁻¹ := hg_conj_a.symm
      _ = (a₀.1 * g) * g⁻¹ := by rw [hP_comm g a₀.1 hg_in_P₀ a₀.2]
      _ = a₀.1 := by group))

/-- Case $(r, s) = (0, 3)$ with $(g_1, g_2, g_3) = (2, 3, 5)$ and $|G| = 60$ (`line 545`). -/
theorem case_zero_three_icosahedral (G : Subgroup SO3) [Finite G] (hcard : Nat.card G = 60)
    (x₁ x₂ x₃ : axisSet G)
    (hx₁_idx : (axisFixSubgroup G x₁.1).relIndex (axisStabilizer G x₁.1) = 2)
    (hx₁_card : Nat.card (axisFixSubgroup G x₁.1) = 2)
    (hx₂_idx : (axisFixSubgroup G x₂.1).relIndex (axisStabilizer G x₂.1) = 2)
    (hx₂_card : Nat.card (axisFixSubgroup G x₂.1) = 3)
    (hx₃_idx : (axisFixSubgroup G x₃.1).relIndex (axisStabilizer G x₃.1) = 2)
    (hx₃_card : Nat.card (axisFixSubgroup G x₃.1) = 5)
    (horb_cover : ∀ y : axisSet G,
      y ∈ MulAction.orbit G x₁ ∨ y ∈ MulAction.orbit G x₂ ∨ y ∈ MulAction.orbit G x₃) :
    Nonempty (G ≃* alternatingGroup (Fin 5)) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have horb₁_card : Nat.card (MulAction.orbit G x₁) = 15 := by
    rw [card_orbit_of_relIndex x₁ hx₁_idx hx₁_card (by omega), hcard]
  have horb₂_card : Nat.card (MulAction.orbit G x₂) = 10 := by
    rw [card_orbit_of_relIndex x₂ hx₂_idx hx₂_card (by omega), hcard]
  have horb₃_card : Nat.card (MulAction.orbit G x₃) = 6 := by
    rw [card_orbit_of_relIndex x₃ hx₃_idx hx₃_card (by omega), hcard]
  have hsimple := isSimpleGroup_of_order_sixty G hcard x₁ x₂ x₃
    hx₁_card hx₂_card hx₃_card horb₁_card horb₂_card horb₃_card horb_cover
  have hn₂_eq_5 := sylow_two_card_eq_five_of_icosahedral G hcard x₁ x₂ x₃
    hx₁_idx hx₁_card hx₂_card hx₃_card horb_cover
  let P₀ : Sylow 2 G := Classical.arbitrary _
  let N₀ := Subgroup.normalizer ((P₀ : Subgroup G) : Set G)
  have hn₂_eq_idx : Nat.card (Sylow 2 G) = N₀.index := Sylow.card_eq_index_normalizer P₀
  have hcos_card : Nat.card (G ⧸ N₀) = 5 := by
    rw [← Subgroup.index_eq_card, ← hn₂_eq_idx, hn₂_eq_5]
  let _ : Fintype (G ⧸ N₀) := Fintype.ofFinite _
  let e : (G ⧸ N₀) ≃ Fin 5 :=
    Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, hcos_card])
  let φ : G →* Equiv.Perm (Fin 5) :=
    e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom G (G ⧸ N₀))
  have hker_le : φ.ker ≤ N₀ := fun g hg => by
    have hperm := Equiv.ext_iff.mp
      (e.permCongrHom.injective (hg.trans (map_one _).symm)) (QuotientGroup.mk (1 : G))
    simp only [MulAction.toPermHom_apply, Equiv.Perm.coe_one, id_eq] at hperm
    simpa using N₀.inv_mem (QuotientGroup.eq.mp hperm)
  have hφ_ne_top : φ.ker ≠ ⊤ := fun htop => by
    have hN₀_top : N₀ = ⊤ := eq_top_iff.mpr (htop ▸ hker_le)
    have hidx1 : N₀.index = 1 := Subgroup.index_eq_one.mpr hN₀_top
    rw [← hn₂_eq_idx, hn₂_eq_5] at hidx1; omega
  have hφ_inj : Function.Injective φ :=
    (MonoidHom.ker_eq_bot_iff φ).mp ((hsimple.2 φ.ker).resolve_right hφ_ne_top)
  have hrange_idx : φ.range.index = 2 := by
    have hmul := φ.range.card_mul_index
    rw [(nat_card_range_of_injective φ hφ_inj).trans hcard, Nat.card_perm, Nat.card_fin] at hmul
    norm_num [Nat.factorial] at hmul; omega
  exact ⟨(mulEquivRangeOfInjective φ hφ_inj).trans
    (MulEquiv.subgroupCongr (Equiv.Perm.eq_alternatingGroup_of_index_eq_two hrange_idx))⟩

end Papers.arxiv_2305_00722
