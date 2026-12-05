module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsvi Kopelowitz, Ariel Korin, Liam Roditty,
   "On the Space Usage of Approximate Distance Oracles with Sub-2 Stretch", arXiv:2310.12239,
   https://arxiv.org/abs/2310.12239. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.CellProbe.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Carter–Wegman Two-Level FKS Static Dictionary in `Cslib.CellProbe`

This module constructs a self-contained static cell-probe dictionary on `Cslib.CellProbe.Mem`
using Carter–Wegman 2-universal hashing modulo a Bertrand prime and Fredman–Komlós–Szemerédi
(FKS) two-level hashing. It is used to compile the distance tables of the Section 4 approximate
distance oracle (`arXiv:2310.12239`) into a genuine constant-probe static cell-probe data
structure with linear space `8 M + 3` words and `≤ 9` worst-case cell probes per lookup.

## Main definitions

- `Papers.arxiv_2310_12239.readOpt`: safe bounded cell read (`≤ 1` probe).
- `Papers.arxiv_2310_12239.fksPrime`, `cwHash`: Bertrand prime and Carter–Wegman hash family.
- `Papers.arxiv_2310_12239.fksLookup`: uniform `ProbeTree` lookup (`≤ 9` probes).
- `Papers.arxiv_2310_12239.fksBuild`: preprocessing any partial map of support `≤ M` into
  `Mem (8 * M + 3) w`.

## Main results

- `Papers.arxiv_2310_12239.fksLookup_depth_le`: worst-case query depth is at most `9`.
- `Papers.arxiv_2310_12239.fksLookup_eval_fksBuild`: exact key-value retrieval for every key.
-/

public section

namespace Papers.arxiv_2310_12239

open Finset Cslib.CellProbe

/-- Safe cell read returning `some (m addr)` if `addr < S`, and `none` otherwise (at most `1`
probe). -/
def readOpt {S w : ℕ} (addr : ℕ) : ProbeTree S w (Option ℕ) :=
  if h : addr < S then (fun v : Fin (2 ^ w) => some v.1) <$> ProbeTree.read ⟨addr, h⟩
  else pure none

theorem eval_readOpt {S w : ℕ} (addr : ℕ) (m : Mem S w) :
    (readOpt (S := S) (w := w) addr).eval m =
      if h : addr < S then some (m ⟨addr, h⟩).1 else none := by
  unfold readOpt
  split_ifs with h
  · simp [ProbeTree.eval]
  · rfl

theorem nextMem_readOpt {S w : ℕ} (addr : ℕ) (m : Mem S w) :
    (readOpt (S := S) (w := w) addr).nextMem m = m := by
  unfold readOpt
  split_ifs with h
  · simp [ProbeTree.nextMem]
  · rfl

theorem depth_readOpt_bind_le {S w : ℕ} {α : Type} (addr : ℕ)
    (k : Option ℕ → ProbeTree S w α) {d : ℕ} (hk : ∀ o, (k o).depth ≤ d) :
    (readOpt (S := S) (w := w) addr >>= k).depth ≤ d + 1 := by
  unfold readOpt
  split_ifs with h
  · change (ProbeTree.read ⟨addr, h⟩ >>= fun v : Fin (2 ^ w) => k (some v.1)).depth ≤ d + 1
    change Finset.univ.sup (fun v : Fin (2 ^ w) => (k (some v.1)).depth) + 1 ≤ d + 1
    exact Nat.add_le_add_right (Finset.sup_le fun v _ => hk (some v.1)) 1
  · simp only [pure_bind]
    exact (hk none).trans (Nat.le_succ d)

/-- Smallest prime strictly greater than `max 2 (U + 1)`. By Bertrand's postulate,
`U + 1 < fksPrime U ≤ 2 * max 2 (U + 1)`. -/
noncomputable def fksPrime (U : ℕ) : ℕ :=
  Nat.find (Nat.exists_prime_lt_and_le_two_mul (max 2 (U + 1)) (by omega))

theorem fksPrime_prime (U : ℕ) : (fksPrime U).Prime :=
  (Nat.find_spec (Nat.exists_prime_lt_and_le_two_mul (max 2 (U + 1)) (by omega))).1

theorem lt_fksPrime (U : ℕ) : U + 1 < fksPrime U :=
  lt_of_le_of_lt (le_max_right 2 (U + 1))
    (Nat.find_spec (Nat.exists_prime_lt_and_le_two_mul (max 2 (U + 1)) (by omega))).2.1

theorem fksPrime_le (U : ℕ) : fksPrime U ≤ 2 * max 2 (U + 1) :=
  (Nat.find_spec (Nat.exists_prime_lt_and_le_two_mul (max 2 (U + 1)) (by omega))).2.2

/-- Carter–Wegman hash function `((a * x + b) % p) % m`. -/
def cwHash (p m a b x : ℕ) : ℕ :=
  ((a * x + b) % p) % m

/-- Carter–Wegman 2-universality: for prime `p`, `m ≥ 1`, and distinct `x, y < p`,
`m * #collisions ≤ p * (p - 1)`. -/
private theorem cwHash_two_universal {p m x y : ℕ} (hp : p.Prime)
    (hx : x < p) (hy : y < p) (hxy : x ≠ y) :
    m * ((Finset.univ : Finset (Fin (p - 1) × Fin p)).filter fun ab =>
      cwHash p m (ab.1.1 + 1) ab.2.1 x = cwHash p m (ab.1.1 + 1) ab.2.1 y).card ≤
      p * (p - 1) := by
  classical
  have _ : Fact p.Prime := ⟨hp⟩
  let S := (Finset.univ : Finset (Fin (p - 1) × Fin p)).filter fun ab =>
    cwHash p m (ab.1.1 + 1) ab.2.1 x = cwHash p m (ab.1.1 + 1) ab.2.1 y
  let φ : Fin (p - 1) × Fin p → Fin p × Fin p := fun ab =>
    (⟨((ab.1.1 + 1) * x + ab.2.1) % p, Nat.mod_lt _ hp.pos⟩,
     ⟨((ab.1.1 + 1) * y + ab.2.1) % p, Nat.mod_lt _ hp.pos⟩)
  have hφ_inj : Function.Injective φ := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    have hx_ne : (x : ZMod p) ≠ (y : ZMod p) := by
      intro heq
      have h1 := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy] at h1
      exact hxy h1
    have h1 : (((a₁.1 + 1) * x + b₁.1 : ℕ) : ZMod p) =
        (((a₂.1 + 1) * x + b₂.1 : ℕ) : ZMod p) := by
      rw [ZMod.natCast_eq_natCast_iff']
      exact congrArg (fun q => q.1.1) h
    have h2 : (((a₁.1 + 1) * y + b₁.1 : ℕ) : ZMod p) =
        (((a₂.1 + 1) * y + b₂.1 : ℕ) : ZMod p) := by
      rw [ZMod.natCast_eq_natCast_iff']
      exact congrArg (fun q => q.2.1) h
    push_cast at h1 h2
    have hdiff : (((a₁.1 : ZMod p) + 1) - ((a₂.1 : ZMod p) + 1)) *
        ((x : ZMod p) - (y : ZMod p)) = 0 := by linear_combination h1 - h2
    have ha_eq_z : ((a₁.1 : ZMod p) + 1) = ((a₂.1 : ZMod p) + 1) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hx_ne))
    have ha_eq_z' : ((a₁.1 + 1 : ℕ) : ZMod p) = ((a₂.1 + 1 : ℕ) : ZMod p) := by
      push_cast; exact ha_eq_z
    have ha_val := congrArg ZMod.val ha_eq_z'
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at ha_val
    have ha_eq : a₁ = a₂ := Fin.ext (by omega)
    subst ha_eq
    have hb_eq_z : (b₁.1 : ZMod p) = (b₂.1 : ZMod p) := by linear_combination h1
    have hb_val := congrArg ZMod.val hb_eq_z
    rw [ZMod.val_natCast_of_lt b₁.2, ZMod.val_natCast_of_lt b₂.2] at hb_val
    exact Prod.ext rfl (Fin.ext hb_val)
  have hφ_sub : S.image φ ⊆
      (Finset.univ : Finset (Fin p × Fin p)).filter fun uv =>
        uv.1 ≠ uv.2 ∧ uv.1.1 % m = uv.2.1 % m := by
    intro uv huv
    rcases Finset.mem_image.mp huv with ⟨⟨a, b⟩, hab, rfl⟩
    have hcoll := (Finset.mem_filter.mp hab).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hcoll⟩
    intro heq
    have hval : ((a.1 + 1) * x + b.1) % p = ((a.1 + 1) * y + b.1) % p := congrArg Fin.val heq
    have hzeq : (((a.1 + 1) * x + b.1 : ℕ) : ZMod p) =
        (((a.1 + 1) * y + b.1 : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff' ..).mpr hval
    push_cast at hzeq
    have hmul : ((a.1 : ZMod p) + 1) * ((x : ZMod p) - (y : ZMod p)) = 0 := by
      linear_combination hzeq
    have ha_ne : ((a.1 : ZMod p) + 1) ≠ 0 := by
      intro h0
      have h0' : ((a.1 + 1 : ℕ) : ZMod p) = 0 := by push_cast; exact h0
      have hv := congrArg ZMod.val h0'
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
      omega
    have hxy_z : (x : ZMod p) = (y : ZMod p) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left ha_ne)
    have hxy_val := congrArg ZMod.val hxy_z
    rw [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy] at hxy_val
    exact hxy hxy_val
  have hfiber : ∀ u : Fin p,
      ((Finset.univ : Finset (Fin p)).filter fun v => u ≠ v ∧ u.1 % m = v.1 % m).card ≤
        (p - 1) / m := by
    intro u
    let T := (Finset.univ : Finset (Fin p)).filter fun v => u.1 % m = v.1 % m
    have huT : u ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hfilt_eq : ((Finset.univ : Finset (Fin p)).filter fun v => u ≠ v ∧ u.1 % m = v.1 % m) =
        T.erase u := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, T]
      exact ⟨fun ⟨hne, hmod⟩ => ⟨hne.symm, hmod⟩, fun ⟨hne, hmod⟩ => ⟨hne.symm, hmod⟩⟩
    rw [hfilt_eq]
    have hT_le : T.card ≤ (p - 1) / m + 1 := by
      have himg : T.image (fun v : Fin p => v.1 / m) ⊆ Finset.range ((p - 1) / m + 1) := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨v, _, rfl⟩
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
      have hinj : Set.InjOn (fun v : Fin p => v.1 / m) (T : Set (Fin p)) := by
        intro v₁ hv₁ v₂ hv₂ hq
        dsimp only at hq
        have hm₁ : u.1 % m = v₁.1 % m := (Finset.mem_filter.mp hv₁).2
        have hm₂ : u.1 % m = v₂.1 % m := (Finset.mem_filter.mp hv₂).2
        apply Fin.ext
        have hd₁ : m * (v₁.1 / m) + v₁.1 % m = v₁.1 := Nat.div_add_mod v₁.1 m
        have hd₂ : m * (v₂.1 / m) + v₂.1 % m = v₂.1 := Nat.div_add_mod v₂.1 m
        rw [← hq, ← hm₂, hm₁] at hd₂
        omega
      calc T.card
          = (T.image (fun v : Fin p => v.1 / m)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range ((p - 1) / m + 1)).card := Finset.card_le_card himg
        _ = (p - 1) / m + 1 := Finset.card_range _
    rw [Finset.card_erase_of_mem huT]
    exact Nat.sub_le_of_le_add hT_le
  have hcard_S : S.card ≤ p * ((p - 1) / m) := by
    calc S.card
        = (S.image φ).card := (Finset.card_image_of_injective S hφ_inj).symm
      _ ≤ ((Finset.univ : Finset (Fin p × Fin p)).filter fun uv =>
            uv.1 ≠ uv.2 ∧ uv.1.1 % m = uv.2.1 % m).card := Finset.card_le_card hφ_sub
      _ = ∑ u : Fin p,
            ((Finset.univ : Finset (Fin p)).filter fun v => u ≠ v ∧ u.1 % m = v.1 % m).card := by
          simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
          rw [← Finset.sum_product']
          rfl
      _ ≤ ∑ _u : Fin p, (p - 1) / m := Finset.sum_le_sum fun u _ => hfiber u
      _ = p * ((p - 1) / m) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  calc m * S.card
      ≤ m * (p * ((p - 1) / m)) := Nat.mul_le_mul_left m hcard_S
    _ = p * (m * ((p - 1) / m)) := by ring
    _ ≤ p * (p - 1) := Nat.mul_le_mul_left p (Nat.mul_div_le (p - 1) m)

/-- Existence of a top-level Carter–Wegman seed `(a₀, b₀)` with `∑ b_j^2 ≤ 2 * |K|`. -/
private theorem exists_fks_top_seed {U : ℕ} (K : Finset (Fin U)) (hK : K.Nonempty) :
    ∃ a₀ b₀ : ℕ, 1 ≤ a₀ ∧ a₀ < fksPrime U ∧ b₀ < fksPrime U ∧
      ∑ j ∈ Finset.range K.card,
        (K.filter fun x => cwHash (fksPrime U) K.card a₀ b₀ x.1 = j).card ^ 2 ≤ 2 * K.card := by
  classical
  set p := fksPrime U
  set M := K.card
  have hp : p.Prime := fksPrime_prime U
  have hM : 1 ≤ M := Finset.card_pos.mpr hK
  let seeds := (Finset.univ : Finset (Fin (p - 1) × Fin p))
  have hseeds_card : seeds.card = (p - 1) * p := by simp [seeds]
  have hseeds_ne : seeds.Nonempty := by
    rw [← Finset.card_pos, hseeds_card]
    exact Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) hp.pos
  have hsq_eq : ∀ ab : Fin (p - 1) × Fin p,
      ∑ j ∈ Finset.range M,
        (K.filter fun x => cwHash p M (ab.1.1 + 1) ab.2.1 x.1 = j).card ^ 2 =
      M + ∑ x ∈ K, ∑ y ∈ K.erase x,
        if cwHash p M (ab.1.1 + 1) ab.2.1 x.1 = cwHash p M (ab.1.1 + 1) ab.2.1 y.1
        then 1 else 0 := by
    intro ab
    have h1 : ∑ j ∈ Finset.range M,
        (K.filter fun x => cwHash p M (ab.1.1 + 1) ab.2.1 x.1 = j).card ^ 2 =
        ∑ x ∈ K, ∑ y ∈ K,
          if cwHash p M (ab.1.1 + 1) ab.2.1 x.1 = cwHash p M (ab.1.1 + 1) ab.2.1 y.1
          then 1 else 0 := by
      have hsq : ∀ j, (K.filter fun x => cwHash p M (ab.1.1 + 1) ab.2.1 x.1 = j).card ^ 2 =
          ∑ x ∈ K, ∑ y ∈ K,
            if cwHash p M (ab.1.1 + 1) ab.2.1 x.1 = j ∧ cwHash p M (ab.1.1 + 1) ab.2.1 y.1 = j
            then 1 else 0 := by
        intro j
        rw [sq, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by split_ifs <;> simp_all
      simp_rw [hsq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hxy : cwHash p M (ab.1.1 + 1) ab.2.1 x.1 = cwHash p M (ab.1.1 + 1) ab.2.1 y.1
      · rw [ite_eq_left hxy]
        have hlt : cwHash p M (ab.1.1 + 1) ab.2.1 x.1 ∈ Finset.range M :=
          Finset.mem_range.mpr (Nat.mod_lt _ hM)
        rw [Finset.sum_eq_single (cwHash p M (ab.1.1 + 1) ab.2.1 x.1)]
        · simp [hxy]
        · intro j _ hj; rw [ite_eq_right]; tauto
        · intro hnot; exact absurd hlt hnot
      · rw [ite_eq_right hxy]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [ite_eq_right]; intro ⟨h1, h2⟩; exact hxy (h1.trans h2.symm)
    rw [h1]
    have hsplit : ∑ x ∈ K, ∑ y ∈ K,
        (if cwHash p M (ab.1.1 + 1) ab.2.1 x.1 = cwHash p M (ab.1.1 + 1) ab.2.1 y.1 then 1 else 0) =
        ∑ x ∈ K, (1 + ∑ y ∈ K.erase x,
          if cwHash p M (ab.1.1 + 1) ab.2.1 x.1 = cwHash p M (ab.1.1 + 1) ab.2.1 y.1
          then 1 else 0) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [← Finset.add_sum_erase K _ hx, ite_eq_left rfl]
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  have hsum_le : M * ∑ ab ∈ seeds, ∑ j ∈ Finset.range M,
      (K.filter fun x => cwHash p M (ab.1.1 + 1) ab.2.1 x.1 = j).card ^ 2 ≤
      M * (2 * M * (p * (p - 1))) := by
    simp_rw [hsq_eq]
    rw [Finset.sum_add_distrib, Finset.sum_const, hseeds_card, smul_eq_mul, mul_add]
    have hcoll_sum : M * ∑ ab ∈ seeds, ∑ x ∈ K, ∑ y ∈ K.erase x,
        (if cwHash p M (ab.1.1 + 1) ab.2.1 x.1 = cwHash p M (ab.1.1 + 1) ab.2.1 y.1 then 1 else 0) ≤
        M * (M - 1) * (p * (p - 1)) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      calc ∑ x ∈ K, M * ∑ ab ∈ seeds, ∑ y ∈ K.erase x,
              (if cwHash p M (ab.1.1 + 1) ab.2.1 x.1 = cwHash p M (ab.1.1 + 1) ab.2.1 y.1
                then 1 else 0)
          = ∑ x ∈ K, ∑ y ∈ K.erase x,
              M * (seeds.filter fun ab =>
                cwHash p M (ab.1.1 + 1) ab.2.1 x.1 = cwHash p M (ab.1.1 + 1) ab.2.1 y.1).card := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        _ ≤ ∑ x ∈ K, ∑ _y ∈ K.erase x, p * (p - 1) := by
            refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y hy => ?_
            have hne : x.1 ≠ y.1 := fun h => (Finset.mem_erase.mp hy).1 (Fin.ext h).symm
            have hx_lt : x.1 < p := lt_trans x.2 (lt_trans (Nat.lt_succ_self U) (lt_fksPrime U))
            have hy_lt : y.1 < p := lt_trans y.2 (lt_trans (Nat.lt_succ_self U) (lt_fksPrime U))
            exact cwHash_two_universal hp hx_lt hy_lt hne
        _ = M * (M - 1) * (p * (p - 1)) := by
            have h1 : ∀ x ∈ K, ∑ _y ∈ K.erase x, p * (p - 1) = (M - 1) * (p * (p - 1)) :=
              fun x hx => by rw [Finset.sum_const, Finset.card_erase_of_mem hx, smul_eq_mul]
            rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_assoc]
    have hMsub : M * (M - 1) ≤ M * M := Nat.mul_le_mul_left M (Nat.sub_le M 1)
    have h2 : M * ((p - 1) * p * M) + M * (M - 1) * (p * (p - 1)) ≤
        M * (2 * M * (p * (p - 1))) := by
      calc M * ((p - 1) * p * M) + M * (M - 1) * (p * (p - 1))
          ≤ M * ((p - 1) * p * M) + M * M * (p * (p - 1)) :=
            Nat.add_le_add_left (Nat.mul_le_mul_right _ hMsub) _
        _ = M * (2 * M * (p * (p - 1))) := by ring
    omega
  have hsum_le' : ∑ ab ∈ seeds, ∑ j ∈ Finset.range M,
      (K.filter fun x => cwHash p M (ab.1.1 + 1) ab.2.1 x.1 = j).card ^ 2 ≤
      2 * M * (p * (p - 1)) := Nat.le_of_mul_le_mul_left hsum_le hM
  obtain ⟨⟨a, b⟩, -, hab⟩ : ∃ ab ∈ seeds,
      ∑ j ∈ Finset.range M,
        (K.filter fun x => cwHash p M (ab.1.1 + 1) ab.2.1 x.1 = j).card ^ 2 ≤ 2 * M := by
    by_contra hall
    push Not at hall
    have hgt : seeds.card * (2 * M) <
        ∑ ab ∈ seeds, ∑ j ∈ Finset.range M,
          (K.filter fun x => cwHash p M (ab.1.1 + 1) ab.2.1 x.1 = j).card ^ 2 := by
      have h := Finset.sum_lt_sum_of_nonempty hseeds_ne hall
      rwa [Finset.sum_const, smul_eq_mul] at h
    rw [hseeds_card] at hgt
    have hcomm : (p - 1) * p * (2 * M) = 2 * M * (p * (p - 1)) := by ring
    omega
  exact ⟨a.1 + 1, b.1, by omega, by omega, b.2, hab⟩

/-- Existence of a collision-free secondary Carter–Wegman seed `(a, b)` into `|B|^2` slots. -/
private theorem exists_fks_sec_seed {U : ℕ} (B : Finset (Fin U)) (hB : B.Nonempty) :
    ∃ a b : ℕ, 1 ≤ a ∧ a < fksPrime U ∧ b < fksPrime U ∧
      Set.InjOn (fun x : Fin U => cwHash (fksPrime U) (B.card ^ 2) a b x.1) (B : Set (Fin U)) := by
  classical
  set p := fksPrime U
  set m := B.card ^ 2
  have hp : p.Prime := fksPrime_prime U
  have hB_pos : 1 ≤ B.card := Finset.card_pos.mpr hB
  have hm : 1 ≤ m := by
    change 1 ≤ B.card ^ 2
    exact Nat.one_le_pow 2 B.card hB_pos
  let seeds := (Finset.univ : Finset (Fin (p - 1) × Fin p))
  have hseeds_card : seeds.card = (p - 1) * p := by simp [seeds]
  have hcoll_lt : m * ∑ ab ∈ seeds, ∑ x ∈ B, ∑ y ∈ B.erase x,
      (if cwHash p m (ab.1.1 + 1) ab.2.1 x.1 = cwHash p m (ab.1.1 + 1) ab.2.1 y.1 then 1 else 0) <
      m * (p * (p - 1)) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    calc ∑ x ∈ B, m * ∑ ab ∈ seeds, ∑ y ∈ B.erase x,
            (if cwHash p m (ab.1.1 + 1) ab.2.1 x.1 = cwHash p m (ab.1.1 + 1) ab.2.1 y.1
              then 1 else 0)
        = ∑ x ∈ B, ∑ y ∈ B.erase x,
            m * (seeds.filter fun ab =>
              cwHash p m (ab.1.1 + 1) ab.2.1 x.1 = cwHash p m (ab.1.1 + 1) ab.2.1 y.1).card := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      _ ≤ ∑ x ∈ B, ∑ _y ∈ B.erase x, p * (p - 1) := by
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y hy => ?_
          have hne : x.1 ≠ y.1 := fun h => (Finset.mem_erase.mp hy).1 (Fin.ext h).symm
          have hx_lt : x.1 < p := lt_trans x.2 (lt_trans (Nat.lt_succ_self U) (lt_fksPrime U))
          have hy_lt : y.1 < p := lt_trans y.2 (lt_trans (Nat.lt_succ_self U) (lt_fksPrime U))
          exact cwHash_two_universal hp hx_lt hy_lt hne
      _ = B.card * (B.card - 1) * (p * (p - 1)) := by
          have h1 : ∀ x ∈ B, ∑ _y ∈ B.erase x, p * (p - 1) = (B.card - 1) * (p * (p - 1)) :=
            fun x hx => by rw [Finset.sum_const, Finset.card_erase_of_mem hx, smul_eq_mul]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_assoc]
      _ < m * (p * (p - 1)) := by
          have hlt_b : B.card * (B.card - 1) < B.card ^ 2 := by
            rw [sq]
            exact Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hB_pos (by decide)) hB_pos
          exact Nat.mul_lt_mul_of_pos_right hlt_b (Nat.mul_pos hp.pos (Nat.sub_pos_of_lt hp.one_lt))
  have hsum_lt : ∑ ab ∈ seeds, ∑ x ∈ B, ∑ y ∈ B.erase x,
      (if cwHash p m (ab.1.1 + 1) ab.2.1 x.1 = cwHash p m (ab.1.1 + 1) ab.2.1 y.1 then 1 else 0) <
      seeds.card := by
    rw [hseeds_card]
    have hcomm : p * (p - 1) = (p - 1) * p := mul_comm _ _
    rw [hcomm] at hcoll_lt
    exact Nat.lt_of_mul_lt_mul_left hcoll_lt
  obtain ⟨⟨a, b⟩, -, hzero⟩ : ∃ ab ∈ seeds, ∑ x ∈ B, ∑ y ∈ B.erase x,
      (if cwHash p m (ab.1.1 + 1) ab.2.1 x.1 = cwHash p m (ab.1.1 + 1) ab.2.1 y.1
        then 1 else 0) = 0 := by
    by_contra hall
    push Not at hall
    have hge : seeds.card ≤ ∑ ab ∈ seeds, ∑ x ∈ B, ∑ y ∈ B.erase x,
        (if cwHash p m (ab.1.1 + 1) ab.2.1 x.1 = cwHash p m (ab.1.1 + 1) ab.2.1 y.1
          then 1 else 0) := by
      calc seeds.card = ∑ _ab ∈ seeds, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun ab hab => Nat.pos_of_ne_zero (hall ab hab)
    omega
  refine ⟨a.1 + 1, b.1, by omega, by omega, b.2, fun x hx y hy heq => ?_⟩
  by_contra hxy
  have hxB : x ∈ B := hx
  have hyB : y ∈ B.erase x := Finset.mem_erase.mpr ⟨Ne.symm hxy, hy⟩
  have h1 : 1 ≤ ∑ y' ∈ B.erase x,
      (if cwHash p m (a.1 + 1) b.1 x.1 = cwHash p m (a.1 + 1) b.1 y'.1 then 1 else 0) := by
    have := Finset.single_le_sum (f := fun y' =>
      if cwHash p m (a.1 + 1) b.1 x.1 = cwHash p m (a.1 + 1) b.1 y'.1 then 1 else 0)
      (fun _ _ => Nat.zero_le _) hyB
    simpa [heq] using this
  have h2 : (∑ y' ∈ B.erase x,
      if cwHash p m (a.1 + 1) b.1 x.1 = cwHash p m (a.1 + 1) b.1 y'.1 then 1 else 0) ≤
      ∑ x' ∈ B, ∑ y' ∈ B.erase x',
        if cwHash p m (a.1 + 1) b.1 x'.1 = cwHash p m (a.1 + 1) b.1 y'.1 then 1 else 0 :=
    Finset.single_le_sum (f := fun x' => ∑ y' ∈ B.erase x',
      if cwHash p m (a.1 + 1) b.1 x'.1 = cwHash p m (a.1 + 1) b.1 y'.1 then 1 else 0)
      (fun _ _ => Nat.zero_le _) hxB
  have hpos : 1 ≤ ∑ x' ∈ B, ∑ y' ∈ B.erase x',
      if cwHash p m (a.1 + 1) b.1 x'.1 = cwHash p m (a.1 + 1) b.1 y'.1 then 1 else 0 :=
    h1.trans h2
  rw [hzero] at hpos
  omega

/-- Uniform FKS cell-probe lookup tree for key `k : Fin U` in `8 * M + 3` cells of `w`-bit words.
Completely independent of the stored dictionary; uses at most `9` cell probes. -/
noncomputable def fksLookup (U M w : ℕ) (k : Fin U) : ProbeTree (8 * M + 3) w (Option ℕ) :=
  let p := fksPrime U
  readOpt 0 >>= fun oM =>
  readOpt 1 >>= fun oa₀ =>
  readOpt 2 >>= fun ob₀ =>
  match oM, oa₀, ob₀ with
  | some M', some a₀, some b₀ =>
    if M' = 0 then pure none
    else
      let j := cwHash p M' a₀ b₀ k.1
      readOpt (3 + 4 * j) >>= fun oOff =>
      readOpt (3 + 4 * j + 1) >>= fun oMj =>
      readOpt (3 + 4 * j + 2) >>= fun oAj =>
      readOpt (3 + 4 * j + 3) >>= fun oBj =>
      match oOff, oMj, oAj, oBj with
      | some off, some mj, some aj, some bj =>
        if mj = 0 then pure none
        else
          let s := off + 2 * cwHash p mj aj bj k.1
          readOpt s >>= fun oKey =>
          readOpt (s + 1) >>= fun oVal =>
          match oKey, oVal with
          | some key1, some val =>
            if key1 = k.1 + 1 then pure (some val) else pure none
          | _, _ => pure none
      | _, _, _, _ => pure none
  | _, _, _ => pure none

/-- Worst-case probe depth of `fksLookup` is at most `9`. -/
theorem fksLookup_depth_le (U M w : ℕ) (k : Fin U) :
    (fksLookup U M w k).depth ≤ 9 := by
  unfold fksLookup
  refine depth_readOpt_bind_le 0 _ fun oM =>
    depth_readOpt_bind_le 1 _ fun oa₀ =>
    depth_readOpt_bind_le 2 _ fun ob₀ => ?_
  cases oM with
  | none => simp
  | some M' =>
    cases oa₀ with
    | none => simp
    | some a₀ =>
      cases ob₀ with
      | none => simp
      | some b₀ =>
        dsimp only
        split_ifs
        · simp
        · refine depth_readOpt_bind_le _ _ fun oOff =>
            depth_readOpt_bind_le _ _ fun oMj =>
            depth_readOpt_bind_le _ _ fun oAj =>
            depth_readOpt_bind_le _ _ fun oBj => ?_
          cases oOff with
          | none => simp
          | some off =>
            cases oMj with
            | none => simp
            | some mj =>
              cases oAj with
              | none => simp
              | some aj =>
                cases oBj with
                | none => simp
                | some bj =>
                  dsimp only
                  split_ifs
                  · simp
                  · refine depth_readOpt_bind_le _ _ fun oKey =>
                      depth_readOpt_bind_le _ _ fun oVal => ?_
                    cases oKey with
                    | none => simp
                    | some key1 =>
                      cases oVal with
                      | none => simp
                      | some val =>
                        dsimp only
                        split_ifs <;> simp

/-- `fksLookup` is read-only and leaves memory unchanged. -/
theorem fksLookup_nextMem (U M w : ℕ) (k : Fin U) (m : Mem (8 * M + 3) w) :
    (fksLookup U M w k).nextMem m = m := by
  have hbind : ∀ {β : Type} (addr : ℕ) (cont : Option ℕ → ProbeTree (8 * M + 3) w β),
      (∀ o, (cont o).nextMem m = m) → (readOpt addr >>= cont).nextMem m = m := by
    intro β addr cont hcont
    rw [ProbeTree.nextMem_bind, nextMem_readOpt]
    exact hcont _
  unfold fksLookup
  refine hbind 0 _ fun oM => hbind 1 _ fun oa₀ => hbind 2 _ fun ob₀ => ?_
  cases oM with
  | none => rfl
  | some M' =>
    cases oa₀ with
    | none => rfl
    | some a₀ =>
      cases ob₀ with
      | none => rfl
      | some b₀ =>
        dsimp only
        split_ifs
        · rfl
        · refine hbind _ _ fun oOff => hbind _ _ fun oMj =>
            hbind _ _ fun oAj => hbind _ _ fun oBj => ?_
          cases oOff with
          | none => rfl
          | some off =>
            cases oMj with
            | none => rfl
            | some mj =>
              cases oAj with
              | none => rfl
              | some aj =>
                cases oBj with
                | none => rfl
                | some bj =>
                  dsimp only
                  split_ifs
                  · rfl
                  · refine hbind _ _ fun oKey => hbind _ _ fun oVal => ?_
                    cases oKey with
                    | none => rfl
                    | some key1 =>
                      cases oVal with
                      | none => rfl
                      | some val =>
                        dsimp only
                        split_ifs <;> rfl

/-- Raw cell value layout for a nonempty FKS table. -/
private noncomputable def fksCellVal {U Vmax : ℕ} (f : Fin U → Option (Fin Vmax))
    (K : Finset (Fin U)) (hK : K.Nonempty) (idx : ℕ) : ℕ := by
  classical
  let p := fksPrime U
  let M' := K.card
  let htop := exists_fks_top_seed K hK
  let a₀ := htop.choose
  let b₀ := htop.choose_spec.choose
  let bucket : ℕ → Finset (Fin U) := fun j => K.filter fun x => cwHash p M' a₀ b₀ x.1 = j
  let secA : ℕ → ℕ := fun j =>
    if hB : (bucket j).Nonempty then (exists_fks_sec_seed (bucket j) hB).choose else 0
  let secB : ℕ → ℕ := fun j =>
    if hB : (bucket j).Nonempty then (exists_fks_sec_seed (bucket j) hB).choose_spec.choose else 0
  let offset : ℕ → ℕ := fun j =>
    3 + 4 * M' + 2 * ∑ i ∈ Finset.range j, (bucket i).card ^ 2
  let slot : Fin U → ℕ := fun x =>
    let j := cwHash p M' a₀ b₀ x.1
    offset j + 2 * cwHash p ((bucket j).card ^ 2) (secA j) (secB j) x.1
  exact
    if idx = 0 then M'
    else if idx = 1 then a₀
    else if idx = 2 then b₀
    else if idx < 3 + 4 * M' then
      let j := (idx - 3) / 4
      let r := (idx - 3) % 4
      if r = 0 then offset j
      else if r = 1 then (bucket j).card ^ 2
      else if r = 2 then secA j
      else secB j
    else
      if hkey : ∃ x ∈ K, slot x = idx then hkey.choose.1 + 1
      else if hval : ∃ x ∈ K, slot x + 1 = idx then
        match f hval.choose with | some y => y.1 | none => 0
      else 0

/-- Compile any partial map `f : Fin U → Option (Fin Vmax)` of support size `≤ M` into an
`(8 * M + 3)`-cell `w`-bit FKS memory image. -/
noncomputable def fksBuild (U Vmax M w : ℕ) (f : Fin U → Option (Fin Vmax))
    (_hcard : (Finset.univ.filter fun k => (f k).isSome).card ≤ M)
    (_hw_p : fksPrime U < 2 ^ w) (_hw_S : 8 * M + 3 < 2 ^ w) (_hw_V : Vmax < 2 ^ w) :
    Mem (8 * M + 3) w := by
  classical
  let K := Finset.univ.filter fun k : Fin U => (f k).isSome
  exact if hK : K.Nonempty then
    fun cell => ⟨fksCellVal f K hK cell.1 % 2 ^ w, Nat.mod_lt _ (Nat.two_pow_pos w)⟩
  else zeroMem (8 * M + 3) w

/-- Exact correctness of the FKS static dictionary: `fksLookup` recovers `(f k).map Fin.val` for
every key `k : Fin U`. -/
theorem fksLookup_eval_fksBuild (U Vmax M w : ℕ) (f : Fin U → Option (Fin Vmax))
    (hcard : (Finset.univ.filter fun k => (f k).isSome).card ≤ M)
    (hw_p : fksPrime U < 2 ^ w) (hw_S : 8 * M + 3 < 2 ^ w) (hw_V : Vmax < 2 ^ w) (k : Fin U) :
    (fksLookup U M w k).eval (fksBuild U Vmax M w f hcard hw_p hw_S hw_V) =
      (f k).map Fin.val := by
  classical
  set K := Finset.univ.filter fun x : Fin U => (f x).isSome
  set m := fksBuild U Vmax M w f hcard hw_p hw_S hw_V
  have hread_bind : ∀ {α : Type} (addr : ℕ) (cont : Option ℕ → ProbeTree (8 * M + 3) w α),
      (readOpt addr >>= cont).eval m =
        (cont (if h : addr < 8 * M + 3 then some (m ⟨addr, h⟩).1 else none)).eval m := by
    intro α addr cont
    rw [ProbeTree.eval_bind, eval_readOpt, nextMem_readOpt]
  by_cases hK : K.Nonempty
  · set p := fksPrime U
    set M' := K.card
    have hM'_pos : 1 ≤ M' := Finset.card_pos.mpr hK
    have hM'_le : M' ≤ M := hcard
    set htop := exists_fks_top_seed K hK
    set a₀ := htop.choose
    set b₀ := htop.choose_spec.choose
    have htop_spec := htop.choose_spec.choose_spec
    have ha₀_lt : a₀ < p := htop_spec.2.1
    have hb₀_lt : b₀ < p := htop_spec.2.2.1
    have hsum_sq : ∑ i ∈ Finset.range M',
        (K.filter fun x => cwHash p M' a₀ b₀ x.1 = i).card ^ 2 ≤ 2 * M' := htop_spec.2.2.2
    let bucket : ℕ → Finset (Fin U) := fun j => K.filter fun x => cwHash p M' a₀ b₀ x.1 = j
    let secA : ℕ → ℕ := fun j =>
      if hB : (bucket j).Nonempty then (exists_fks_sec_seed (bucket j) hB).choose else 0
    let secB : ℕ → ℕ := fun j =>
      if hB : (bucket j).Nonempty then (exists_fks_sec_seed (bucket j) hB).choose_spec.choose else 0
    let offset : ℕ → ℕ := fun j =>
      3 + 4 * M' + 2 * ∑ i ∈ Finset.range j, (bucket i).card ^ 2
    let slot : Fin U → ℕ := fun x =>
      let j := cwHash p M' a₀ b₀ x.1
      offset j + 2 * cwHash p ((bucket j).card ^ 2) (secA j) (secB j) x.1
    have hm_at : ∀ (idx : ℕ) (hidx : idx < 8 * M + 3),
        (m ⟨idx, hidx⟩).1 = fksCellVal f K hK idx % 2 ^ w := by
      intro idx hidx
      dsimp only [m, fksBuild]
      rw [dite_eq_left hK]
    have hcell0 : fksCellVal f K hK 0 = M' := by unfold fksCellVal; simp [M']
    have hcell1 : fksCellVal f K hK 1 = a₀ := by unfold fksCellVal; simp [a₀]
    have hcell2 : fksCellVal f K hK 2 = b₀ := by unfold fksCellVal; simp [b₀]
    have hcell_dir : ∀ j < M',
        fksCellVal f K hK (3 + 4 * j) = offset j ∧
        fksCellVal f K hK (3 + 4 * j + 1) = (bucket j).card ^ 2 ∧
        fksCellVal f K hK (3 + 4 * j + 2) = secA j ∧
        fksCellVal f K hK (3 + 4 * j + 3) = secB j := by
      intro j hj
      have h0 : 3 + 4 * j ≠ 0 ∧ 3 + 4 * j ≠ 1 ∧ 3 + 4 * j ≠ 2 ∧ 3 + 4 * j < 3 + 4 * K.card ∧
          (3 + 4 * j - 3) / 4 = j ∧ (3 + 4 * j - 3) % 4 = 0 := by omega
      have h1 : 3 + 4 * j + 1 ≠ 0 ∧ 3 + 4 * j + 1 ≠ 1 ∧ 3 + 4 * j + 1 ≠ 2 ∧
          3 + 4 * j + 1 < 3 + 4 * K.card ∧ (3 + 4 * j + 1 - 3) / 4 = j ∧
          (3 + 4 * j + 1 - 3) % 4 = 1 := by omega
      have h2 : 3 + 4 * j + 2 ≠ 0 ∧ 3 + 4 * j + 2 ≠ 1 ∧ 3 + 4 * j + 2 ≠ 2 ∧
          3 + 4 * j + 2 < 3 + 4 * K.card ∧ (3 + 4 * j + 2 - 3) / 4 = j ∧
          (3 + 4 * j + 2 - 3) % 4 = 2 := by omega
      have h3 : 3 + 4 * j + 3 ≠ 0 ∧ 3 + 4 * j + 3 ≠ 1 ∧ 3 + 4 * j + 3 ≠ 2 ∧
          3 + 4 * j + 3 < 3 + 4 * K.card ∧ (3 + 4 * j + 3 - 3) / 4 = j ∧
          (3 + 4 * j + 3 - 3) % 4 = 3 := by omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold fksCellVal; dsimp only
        rw [ite_eq_right h0.1, ite_eq_right h0.2.1, ite_eq_right h0.2.2.1,
          ite_eq_left h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2, ite_eq_left rfl]
      · unfold fksCellVal; dsimp only
        rw [ite_eq_right h1.1, ite_eq_right h1.2.1, ite_eq_right h1.2.2.1,
          ite_eq_left h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2,
          ite_eq_right (by decide), ite_eq_left rfl]
      · unfold fksCellVal; dsimp only
        rw [ite_eq_right h2.1, ite_eq_right h2.2.1, ite_eq_right h2.2.2.1,
          ite_eq_left h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2,
          ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
      · unfold fksCellVal; dsimp only
        rw [ite_eq_right h3.1, ite_eq_right h3.2.1, ite_eq_right h3.2.2.1,
          ite_eq_left h3.2.2.2.1, h3.2.2.2.2.1, h3.2.2.2.2.2,
          ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
    have hcell_data : ∀ idx, 3 + 4 * M' ≤ idx →
        fksCellVal f K hK idx =
          if hkey : ∃ x ∈ K, slot x = idx then hkey.choose.1 + 1
          else if hval : ∃ x ∈ K, slot x + 1 = idx then
            match f hval.choose with | some y => y.1 | none => 0
          else 0 := by
      intro idx hge
      have hne : idx ≠ 0 ∧ idx ≠ 1 ∧ idx ≠ 2 ∧ ¬ idx < 3 + 4 * K.card := by omega
      unfold fksCellVal
      dsimp only
      rw [ite_eq_right hne.1, ite_eq_right hne.2.1, ite_eq_right hne.2.2.1,
        ite_eq_right hne.2.2.2]
    have hsum_le : ∀ j ≤ M', ∑ i ∈ Finset.range j, (bucket i).card ^ 2 ≤ 2 * M' := fun j hj =>
      (Finset.sum_le_sum_of_subset (Finset.range_mono hj)).trans hsum_sq
    have hslot_bounds : ∀ x ∈ K,
        let j := cwHash p M' a₀ b₀ x.1
        3 + 4 * M' ≤ slot x ∧ slot x + 1 < 8 * M + 3 ∧
        offset j ≤ slot x ∧ slot x + 1 < offset (j + 1) := by
      intro x hx
      set j := cwHash p M' a₀ b₀ x.1
      have hslot_eq : slot x =
          offset j + 2 * cwHash p ((bucket j).card ^ 2) (secA j) (secB j) x.1 := rfl
      have hj_lt : j < M' := Nat.mod_lt _ hM'_pos
      have hx_b : x ∈ bucket j := Finset.mem_filter.mpr ⟨hx, rfl⟩
      have hbj_pos : 1 ≤ (bucket j).card := Finset.card_pos.mpr ⟨x, hx_b⟩
      have hbj_sq_pos : 0 < (bucket j).card ^ 2 := by nlinarith
      have hhash_lt : cwHash p ((bucket j).card ^ 2) (secA j) (secB j) x.1 < (bucket j).card ^ 2 :=
        Nat.mod_lt _ hbj_sq_pos
      have hoff_ge : 3 + 4 * M' ≤ offset j := by simp only [offset]; omega
      have hoff_succ : offset (j + 1) = offset j + 2 * (bucket j).card ^ 2 := by
        simp only [offset, Finset.sum_range_succ]
        ring
      have hoff_end : offset (j + 1) ≤ 8 * M' + 3 := by
        have hle := hsum_le (j + 1) (by omega)
        simp only [offset]
        omega
      rw [hslot_eq]
      exact ⟨by omega, by omega, by omega, by omega⟩
    have hslot_inj : Set.InjOn slot (K : Set (Fin U)) := by
      intro x hx y hy hxy
      set jx := cwHash p M' a₀ b₀ x.1
      set jy := cwHash p M' a₀ b₀ y.1
      have hbx := hslot_bounds x hx
      have hby := hslot_bounds y hy
      have hoff_mono : ∀ {a b : ℕ}, a ≤ b → offset a ≤ offset b := fun {a b} hab => by
        have hsum_m : ∑ i ∈ Finset.range a, (bucket i).card ^ 2 ≤
            ∑ i ∈ Finset.range b, (bucket i).card ^ 2 :=
          Finset.sum_le_sum_of_subset (Finset.range_mono hab)
        simp only [offset]
        omega
      have hj_eq : jx = jy := by
        rcases lt_trichotomy jx jy with hlt | heq | hgt
        · have hoff_le : offset (jx + 1) ≤ offset jy := hoff_mono (Nat.succ_le_of_lt hlt)
          have h1 : slot x + 1 < offset (jx + 1) := hbx.2.2.2
          have h2 : offset jy ≤ slot y := hby.2.2.1
          omega
        · exact heq
        · have hoff_le : offset (jy + 1) ≤ offset jx := hoff_mono (Nat.succ_le_of_lt hgt)
          have h1 : slot y + 1 < offset (jy + 1) := hby.2.2.2
          have h2 : offset jx ≤ slot x := hbx.2.2.1
          omega
      have hsec_eq : cwHash p ((bucket jx).card ^ 2) (secA jx) (secB jx) x.1 =
          cwHash p ((bucket jx).card ^ 2) (secA jx) (secB jx) y.1 := by
        simp only [slot] at hxy
        change offset jx + 2 * cwHash p ((bucket jx).card ^ 2) (secA jx) (secB jx) x.1 =
          offset jy + 2 * cwHash p ((bucket jy).card ^ 2) (secA jy) (secB jy) y.1 at hxy
        rw [← hj_eq] at hxy
        omega
      have hx_b : x ∈ bucket jx := Finset.mem_filter.mpr ⟨hx, rfl⟩
      have hy_b : y ∈ bucket jx := Finset.mem_filter.mpr ⟨hy, hj_eq.symm⟩
      have hBne : (bucket jx).Nonempty := ⟨x, hx_b⟩
      have hinj := (exists_fks_sec_seed (bucket jx) hBne).choose_spec.choose_spec.2.2.2
      have hsecA_eq : secA jx = (exists_fks_sec_seed (bucket jx) hBne).choose := by
        simp only [secA, dite_eq_left hBne]
      have hsecB_eq : secB jx = (exists_fks_sec_seed (bucket jx) hBne).choose_spec.choose := by
        simp only [secB, dite_eq_left hBne]
      rw [hsecA_eq, hsecB_eq] at hsec_eq
      exact hinj hx_b hy_b hsec_eq
    have hslot_parity : ∀ x ∈ K, ∀ y ∈ K, slot x ≠ slot y + 1 := by
      intro x _ y _ h
      simp only [slot, offset] at h
      omega
    -- Evaluate fksLookup on m.
    unfold fksLookup
    dsimp only
    rw [hread_bind 0, hread_bind 1, hread_bind 2]
    have h0 : (0 : ℕ) < 8 * M + 3 := by omega
    have h1 : (1 : ℕ) < 8 * M + 3 := by omega
    have h2 : (2 : ℕ) < 8 * M + 3 := by omega
    rw [dite_eq_left h0, dite_eq_left h1, dite_eq_left h2,
      hm_at 0 h0, hm_at 1 h1, hm_at 2 h2, hcell0, hcell1, hcell2]
    have hM'_mod : M' % 2 ^ w = M' := Nat.mod_eq_of_lt (by omega)
    have ha₀_mod : a₀ % 2 ^ w = a₀ := Nat.mod_eq_of_lt (lt_trans ha₀_lt hw_p)
    have hb₀_mod : b₀ % 2 ^ w = b₀ := Nat.mod_eq_of_lt (lt_trans hb₀_lt hw_p)
    rw [hM'_mod, ha₀_mod, hb₀_mod]
    dsimp only
    rw [ite_eq_right (Nat.ne_of_gt hM'_pos)]
    set j := cwHash p M' a₀ b₀ k.1
    have hj_lt : j < M' := Nat.mod_lt _ hM'_pos
    have h30 : 3 + 4 * j < 8 * M + 3 := by omega
    have h31 : 3 + 4 * j + 1 < 8 * M + 3 := by omega
    have h32 : 3 + 4 * j + 2 < 8 * M + 3 := by omega
    have h33 : 3 + 4 * j + 3 < 8 * M + 3 := by omega
    rw [hread_bind (3 + 4 * j), hread_bind (3 + 4 * j + 1),
      hread_bind (3 + 4 * j + 2), hread_bind (3 + 4 * j + 3)]
    rw [dite_eq_left h30, dite_eq_left h31, dite_eq_left h32, dite_eq_left h33,
      hm_at _ h30, hm_at _ h31, hm_at _ h32, hm_at _ h33]
    obtain ⟨hc0, hc1, hc2, hc3⟩ := hcell_dir j hj_lt
    rw [hc0, hc1, hc2, hc3]
    have hoff_lt_w : offset j < 2 ^ w := by
      have hle := hsum_le j hj_lt.le
      simp only [offset]; omega
    have hbj_lt_w : (bucket j).card ^ 2 < 2 ^ w := by
      have hle : (bucket j).card ^ 2 ≤ 2 * M' :=
        (Finset.single_le_sum (f := fun i => (bucket i).card ^ 2)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj_lt)).trans hsum_sq
      omega
    have hsecA_lt_w : secA j < 2 ^ w := by
      simp only [secA]
      split_ifs with hB
      · exact lt_trans (exists_fks_sec_seed (bucket j) hB).choose_spec.choose_spec.2.1 hw_p
      · exact Nat.two_pow_pos w
    have hsecB_lt_w : secB j < 2 ^ w := by
      simp only [secB]
      split_ifs with hB
      · exact lt_trans (exists_fks_sec_seed (bucket j) hB).choose_spec.choose_spec.2.2.1 hw_p
      · exact Nat.two_pow_pos w
    rw [Nat.mod_eq_of_lt hoff_lt_w, Nat.mod_eq_of_lt hbj_lt_w,
      Nat.mod_eq_of_lt hsecA_lt_w, Nat.mod_eq_of_lt hsecB_lt_w]
    dsimp only
    cases hfk : f k with
    | some y =>
      have hkK : k ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hfk]⟩
      have hk_b : k ∈ bucket j := Finset.mem_filter.mpr ⟨hkK, rfl⟩
      have hbj_ne : (bucket j).card ^ 2 ≠ 0 := by
        have := Finset.card_pos.mpr ⟨k, hk_b⟩
        nlinarith
      rw [ite_eq_right hbj_ne]
      have hsb := hslot_bounds k hkK
      have hs0 : slot k < 8 * M + 3 := by omega
      have hs1 : slot k + 1 < 8 * M + 3 := hsb.2.1
      change (readOpt (slot k) >>= fun oKey => readOpt (slot k + 1) >>= fun oVal =>
        match oKey, oVal with
        | some key1, some val => if key1 = k.1 + 1 then pure (some val) else pure none
        | _, _ => pure none).eval m = some y.1
      rw [hread_bind (slot k), hread_bind (slot k + 1),
        dite_eq_left hs0, dite_eq_left hs1, hm_at _ hs0, hm_at _ hs1,
        hcell_data (slot k) hsb.1, hcell_data (slot k + 1) (by omega)]
      have hex_k : ∃ x ∈ K, slot x = slot k := ⟨k, hkK, rfl⟩
      have hex_v : ∃ x ∈ K, slot x + 1 = slot k + 1 := ⟨k, hkK, rfl⟩
      have hno_k1 : ¬ ∃ x ∈ K, slot x = slot k + 1 :=
        fun ⟨x, hx, heq⟩ => hslot_parity x hx k hkK heq
      have hchoose_k : hex_k.choose = k :=
        hslot_inj hex_k.choose_spec.1 hkK hex_k.choose_spec.2
      have hchoose_v : hex_v.choose = k :=
        hslot_inj hex_v.choose_spec.1 hkK (Nat.succ.inj hex_v.choose_spec.2)
      rw [dite_eq_left hex_k, dite_eq_right hno_k1, dite_eq_left hex_v,
        hchoose_k, hchoose_v, hfk]
      have hk1_lt : k.1 + 1 < 2 ^ w :=
        lt_trans (lt_trans (Nat.add_lt_add_right k.2 1) (lt_fksPrime U)) hw_p
      have hy_lt : y.1 < 2 ^ w := lt_trans y.2 hw_V
      simp [Nat.mod_eq_of_lt hk1_lt, Nat.mod_eq_of_lt hy_lt]
    | none =>
      have hk_not_K : k ∉ K := by simp [K, hfk]
      by_cases hbj0 : (bucket j).card ^ 2 = 0
      · simp [hbj0]
      · rw [ite_eq_right hbj0]
        set s := offset j + 2 * cwHash p ((bucket j).card ^ 2) (secA j) (secB j) k.1
        rw [hread_bind s, hread_bind (s + 1)]
        split_ifs with hs0 hs1
        · dsimp only
          have hs_ge : 3 + 4 * M' ≤ s := by simp only [s, offset]; omega
          rw [hm_at s hs0, hcell_data s hs_ge]
          by_cases hkey : ∃ x ∈ K, slot x = s
          · rw [dite_eq_left hkey]
            have hx_ne_k : hkey.choose ≠ k := fun h => hk_not_K (h ▸ hkey.choose_spec.1)
            have hx_lt : hkey.choose.1 + 1 < 2 ^ w :=
              lt_trans (lt_trans (Nat.add_lt_add_right hkey.choose.2 1) (lt_fksPrime U)) hw_p
            rw [Nat.mod_eq_of_lt hx_lt]
            have hne_val : hkey.choose.1 ≠ k.1 := fun h => hx_ne_k (Fin.ext h)
            simp [hne_val]
          · rw [dite_eq_right hkey]
            have hno_val : ¬ ∃ x ∈ K, slot x + 1 = s := by
              rintro ⟨x, _, h⟩
              simp only [slot, offset, s] at h
              omega
            rw [dite_eq_right hno_val]
            simp
        · rfl
        · rfl
        · rfl
  · have hfk : f k = none := by
      by_contra hne
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hne
      exact hK ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hy]⟩⟩
    rw [hfk]
    unfold fksLookup
    dsimp only
    rw [hread_bind 0, hread_bind 1, hread_bind 2]
    have h0 : (0 : ℕ) < 8 * M + 3 := by omega
    have h1 : (1 : ℕ) < 8 * M + 3 := by omega
    have h2 : (2 : ℕ) < 8 * M + 3 := by omega
    rw [dite_eq_left h0, dite_eq_left h1, dite_eq_left h2]
    have hm0 : m = zeroMem (8 * M + 3) w := by
      dsimp only [m, fksBuild]
      rw [dite_eq_right hK]
    simp [hm0, zeroMem]

end Papers.arxiv_2310_12239
