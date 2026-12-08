import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.NumberTheory.Chebyshev

/-!
# Clean-Room Formalization of Erdős Problem #1180 (JSP-000985)

Erdős and Graham (1980) asked whether, for every `ε > 0`, there exists a constant `C` such that
for every prime `p`, every residue class modulo `p` can be written as a sum of at most `C`
modular inverses `n⁻¹ (mod p)` with `1 ≤ n ≤ p^ε` and `gcd(n, p) = 1`.

This was proved affirmatively by Shparlinski (2002) and improved by Glibichuk (2006).

## Proof Overview

Given `ε > 0`, set `δ = min (ε / 6) (1 / 20)` and choose `r : ℕ` with `0.40 ≤ r * δ ≤ 0.45`.
For sufficiently large primes `p`:

1. **Prime-reciprocal set `X`:** Let `M = ⌊p^δ⌋₊` and `P` be the set of primes in `(M / 8, M]`.
   Using Chebyshev's bounds (`Mathlib.NumberTheory.Chebyshev`), `|P| ≥ M / (3 log M)`.
   For `r * M^(2r) < p`, the map `S ↦ ∑ q ∈ S, (q : ZMod p)⁻¹` is injective on `r`-subsets of `P`,
   giving a subset `X ⊆ ZMod p` of size `|X| = C(|P|, r) ≫ p^0.40 / (log p)^r` whose elements are
   sums of `r` inverses of integers in `[1, p^(ε/6)]`.
2. **Sum-product expansion and Ruzsa's inequality:** Following the elementary combinatorial
   expansion of Glibichuk–Konyagin (2007), the sets `A₂ = 3 X² - 3 X²` and `A₃ = 13 X³ - 13 X³`
   satisfy `|A₃| ≥ (p - 1) / 2` once `|X|³ ≥ 2 p`. Applying Ruzsa's triangle inequality to
   `Z = 13 X³` gives `2 |U|² ≥ (p - 1) |X|` for the pure sumset `U = Z + Z = 26 X³`, so
   `|U|⁸ > p⁵`.
3. **Bilinear exponential sum covering:** By orthogonality of additive characters on `ZMod p`
   and Cauchy–Schwarz, `|U|⁸ > p⁵` implies `8 (U · U) = ZMod p`, representing every residue
   modulo `p` as a sum of `5408 * r⁶` inverses of `6`-fold products `≤ (p^(ε/6))⁶ = p^ε`.
4. **Small primes:** For `p < P₀(ε)`, every `a : ZMod p` is the sum of `a.val < P₀` copies of `1⁻¹`.
-/

open Finset Filter Real Complex
open scoped Pointwise BigOperators

namespace JSP985

/-- `Represents ε p a s` says that `s` is a multiset of positive integers `n ≤ p^ε` coprime to `p`
whose modular inverses modulo `p` sum to `a`. -/
def Represents (ε : ℝ) (p : ℕ) (a : ZMod p) (s : Multiset ℕ) : Prop :=
  (∀ n ∈ s, 1 ≤ n ∧ (n : ℝ) ≤ (p : ℝ) ^ ε ∧ n.Coprime p) ∧
    (s.map fun n : ℕ ↦ (n : ZMod p)⁻¹).sum = a

/-! ### Section 1: Iterated Finset sums and inverse-sum representations -/

section InvRep

/-- `nsum k S` is the `k`-fold iterated sumset of `S`. -/
def nsum {α : Type*} [AddCommMonoid α] [DecidableEq α] : ℕ → Finset α → Finset α
  | 0, _ => {0}
  | k + 1, S => nsum k S + S

lemma nsum_zero {α : Type*} [AddCommMonoid α] [DecidableEq α] (S : Finset α) :
    nsum 0 S = {0} := rfl

lemma nsum_succ {α : Type*} [AddCommMonoid α] [DecidableEq α] (k : ℕ) (S : Finset α) :
    nsum (k + 1) S = nsum k S + S := rfl

attribute [irreducible] nsum

lemma mem_nsum_succ {α : Type*} [AddCommMonoid α] [DecidableEq α] {k : ℕ} {S : Finset α}
    {x y : α} (hx : x ∈ nsum k S) (hy : y ∈ S) : x + y ∈ nsum (k + 1) S := by
  rw [nsum_succ]
  exact Finset.add_mem_add hx hy

lemma nsum_add_eq {α : Type*} [AddCommMonoid α] [DecidableEq α] (k m : ℕ) (S : Finset α) :
    nsum k S + nsum m S = nsum (k + m) S := by
  induction m with
  | zero =>
    rw [nsum_zero, Nat.add_zero]
    ext x
    simp [Finset.mem_add]
  | succ m ih =>
    rw [nsum_succ, Nat.add_succ, nsum_succ, ← add_assoc, ih]

lemma mem_nsum_add {α : Type*} [AddCommMonoid α] [DecidableEq α] {k m : ℕ} {S : Finset α}
    {x y : α} (hx : x ∈ nsum k S) (hy : y ∈ nsum m S) : x + y ∈ nsum (k + m) S := by
  rw [← nsum_add_eq]
  exact Finset.add_mem_add hx hy

lemma nsum_one {α : Type*} [AddCommMonoid α] [DecidableEq α] (S : Finset α) :
    nsum 1 S = S := by
  rw [nsum_succ, nsum_zero]
  ext x
  simp [Finset.mem_add]

lemma mem_nsum_of_mem {α : Type*} [AddCommMonoid α] [DecidableEq α] {S : Finset α} {x : α}
    (hx : x ∈ S) : x ∈ nsum 1 S := by
  simpa [nsum_one] using hx

lemma nsmul_mem_nsum {α : Type*} [AddCommMonoid α] [DecidableEq α] (k : ℕ) {S : Finset α}
    {x : α} (hx : x ∈ S) : k • x ∈ nsum k S := by
  induction k with
  | zero => simp [nsum_zero]
  | succ k ih =>
    rw [succ_nsmul]
    exact mem_nsum_succ ih hx

lemma sum_fin_mem_nsum {α : Type*} [AddCommMonoid α] [DecidableEq α] {k : ℕ} {S : Finset α}
    (f : Fin k → α) (hf : ∀ i, f i ∈ S) : ∑ i : Fin k, f i ∈ nsum k S := by
  induction k with
  | zero => simp [nsum_zero]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    exact mem_nsum_succ (ih (fun i => f i.castSucc) (fun i => hf i.castSucc)) (hf (Fin.last k))

/-- `InvRep p B k a` means `a : ZMod p` is a sum of at most `k` modular inverses of positive
integers `≤ B` that are coprime to `p`. -/
def InvRep (p : ℕ) (B : ℝ) (k : ℕ) (a : ZMod p) : Prop :=
  ∃ s : Multiset ℕ, s.card ≤ k ∧
    (∀ n ∈ s, 1 ≤ n ∧ (n : ℝ) ≤ B ∧ n.Coprime p) ∧
    (s.map fun n : ℕ ↦ (n : ZMod p)⁻¹).sum = a

lemma invRep_zero (p : ℕ) (B : ℝ) (k : ℕ) : InvRep p B k 0 :=
  ⟨0, Nat.zero_le _, by simp, by simp⟩

lemma invRep_mono {p : ℕ} {B₁ B₂ : ℝ} {k₁ k₂ : ℕ} {a : ZMod p}
    (hB : B₁ ≤ B₂) (hk : k₁ ≤ k₂) (h : InvRep p B₁ k₁ a) : InvRep p B₂ k₂ a := by
  rcases h with ⟨s, hcard, hmem, hsum⟩
  exact ⟨s, hcard.trans hk, fun n hn =>
    let ⟨h1, h2, h3⟩ := hmem n hn
    ⟨h1, h2.trans hB, h3⟩, hsum⟩

lemma invRep_add {p : ℕ} {B : ℝ} {k₁ k₂ : ℕ} {a b : ZMod p}
    (ha : InvRep p B k₁ a) (hb : InvRep p B k₂ b) : InvRep p B (k₁ + k₂) (a + b) := by
  rcases ha with ⟨s₁, hc₁, hm₁, hs₁⟩
  rcases hb with ⟨s₂, hc₂, hm₂, hs₂⟩
  refine ⟨s₁ + s₂, ?_, ?_, ?_⟩
  · simpa using Nat.add_le_add hc₁ hc₂
  · intro n hn
    rcases Multiset.mem_add.mp hn with h | h
    · exact hm₁ n h
    · exact hm₂ n h
  · rw [Multiset.map_add, Multiset.sum_add, hs₁, hs₂]

lemma invRep_mul {p : ℕ} [Fact p.Prime] {B₁ B₂ : ℝ} {k₁ k₂ : ℕ} {a b : ZMod p}
    (ha : InvRep p B₁ k₁ a) (hb : InvRep p B₂ k₂ b) :
    InvRep p (B₁ * B₂) (k₁ * k₂) (a * b) := by
  rcases ha with ⟨s₁, hc₁, hm₁, hs₁⟩
  rcases hb with ⟨s₂, hc₂, hm₂, hs₂⟩
  refine ⟨s₁.bind (fun n₁ : ℕ => s₂.map (fun n₂ : ℕ => n₁ * n₂)), ?_, ?_, ?_⟩
  · rw [Multiset.card_bind]
    have hcomp : Multiset.card ∘ (fun n₁ : ℕ => s₂.map (fun n₂ : ℕ => n₁ * n₂)) =
        (fun _ : ℕ => s₂.card) := by
      funext n₁
      simp [Function.comp]
    rw [hcomp, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul]
    exact Nat.mul_le_mul hc₁ hc₂
  · intro n hn
    rcases Multiset.mem_bind.mp hn with ⟨n₁, hn₁, hn'⟩
    rcases Multiset.mem_map.mp hn' with ⟨n₂, hn₂, rfl⟩
    obtain ⟨h1a, h1b, h1c⟩ := hm₁ n₁ hn₁
    obtain ⟨h2a, h2b, h2c⟩ := hm₂ n₂ hn₂
    refine ⟨by nlinarith, ?_, h1c.mul_left h2c⟩
    push_cast
    exact mul_le_mul h1b h2b (by positivity) (by linarith [show (0 : ℝ) ≤ (n₁ : ℝ) by positivity])
  · rw [Multiset.map_bind, Multiset.sum_bind]
    have hterm :
        (s₁.map fun n₁ : ℕ =>
          ((s₂.map fun n₂ : ℕ => n₁ * n₂).map (fun n : ℕ => (n : ZMod p)⁻¹)).sum) =
        s₁.map (fun n₁ : ℕ =>
          (n₁ : ZMod p)⁻¹ * (s₂.map fun n₂ : ℕ => (n₂ : ZMod p)⁻¹).sum) := by
      congr 1
      funext n₁
      rw [Multiset.map_map]
      have hmul : ((fun n : ℕ => (n : ZMod p)⁻¹) ∘ fun n₂ : ℕ => n₁ * n₂) =
          ((fun x : ZMod p => (n₁ : ZMod p)⁻¹ * x) ∘ fun n₂ : ℕ => (n₂ : ZMod p)⁻¹) := by
        funext n₂
        simp [Function.comp, Nat.cast_mul, mul_comm]
      rw [hmul, ← Multiset.map_map (fun x : ZMod p => (n₁ : ZMod p)⁻¹ * x)
        (fun n₂ : ℕ => (n₂ : ZMod p)⁻¹), Multiset.sum_map_mul_left, Multiset.map_id']
    have hterm2 :
        (s₁.map fun n₁ : ℕ =>
          (n₁ : ZMod p)⁻¹ * (s₂.map fun n₂ : ℕ => (n₂ : ZMod p)⁻¹).sum) =
        (s₁.map fun n₁ : ℕ => (n₁ : ZMod p)⁻¹).map
          (fun x : ZMod p => x * (s₂.map fun n₂ : ℕ => (n₂ : ZMod p)⁻¹).sum) := by
      rw [Multiset.map_map]
      rfl
    rw [hterm, hterm2, Multiset.sum_map_mul_right, Multiset.map_id', hs₁, hs₂]

lemma invRep_nsum {p : ℕ} {B : ℝ} {k m : ℕ} {S : Finset (ZMod p)}
    (hS : ∀ x ∈ S, InvRep p B k x) {y : ZMod p} (hy : y ∈ nsum m S) :
    InvRep p B (m * k) y := by
  induction m generalizing y with
  | zero =>
    rw [nsum_zero, mem_singleton] at hy
    subst hy
    simpa using invRep_zero p B 0
  | succ m ih =>
    rw [nsum_succ] at hy
    rcases Finset.mem_add.mp hy with ⟨u, hu, v, hv, rfl⟩
    rw [Nat.succ_mul]
    exact invRep_add (ih hu) (hS v hv)

lemma invRep_mul_finset {p : ℕ} [Fact p.Prime] {B₁ B₂ : ℝ} {k₁ k₂ : ℕ} {S₁ S₂ : Finset (ZMod p)}
    (h₁ : ∀ x ∈ S₁, InvRep p B₁ k₁ x) (h₂ : ∀ y ∈ S₂, InvRep p B₂ k₂ y)
    {z : ZMod p} (hz : z ∈ S₁ * S₂) :
    InvRep p (B₁ * B₂) (k₁ * k₂) z := by
  rcases Finset.mem_mul.mp hz with ⟨x, hx, y, hy, rfl⟩
  exact invRep_mul (h₁ x hx) (h₂ y hy)

end InvRep

/-! ### Section 2: Glibichuk–Konyagin sum-product expansion and Ruzsa's inequality -/

section Expansion

variable {p : ℕ} [Fact p.Prime]

private lemma card_univ_erase_zero : (Finset.univ.erase (0 : ZMod p)).card = p - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]

/-- Averaging argument (Glibichuk–Konyagin Lemma 3.3): for nonempty `A, B ⊆ ZMod p`, there exists
`ξ ≠ 0` such that `|A| |B| (p - 1) ≤ |A + ξ B| (|A| |B| + p - 1)`. -/
lemma exists_good_dilate (A B : Finset (ZMod p)) (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ ξ : ZMod p, ξ ≠ 0 ∧
      A.card * B.card * (p - 1) ≤
        (A + B.image (ξ * ·)).card * (A.card * B.card + (p - 1)) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp
  let E : ZMod p → ℕ := fun ξ =>
    ∑ z ∈ A + B.image (ξ * ·),
      ((A ×ˢ B).filter fun ab => ab.1 + ξ * ab.2 = z).card ^ 2
  have hE_eq : ∀ ξ : ZMod p,
      E ξ = (((A ×ˢ B) ×ˢ (A ×ˢ B)).filter fun q =>
        q.1.1 + ξ * q.1.2 = q.2.1 + ξ * q.2.2).card := by
    intro ξ
    have hpart : ∀ z ∈ A + B.image (ξ * ·),
        ((A ×ˢ B).filter fun ab => ab.1 + ξ * ab.2 = z).card ^ 2 =
        (((A ×ˢ B) ×ˢ (A ×ˢ B)).filter fun q =>
          q.1.1 + ξ * q.1.2 = z ∧ q.2.1 + ξ * q.2.2 = z).card := by
      intro z _
      rw [sq, ← Finset.card_product]
      congr 1
      ext ⟨ab₁, ab₂⟩
      simp only [Finset.mem_product, Finset.mem_filter]
      tauto
    calc
      E ξ = ∑ z ∈ A + B.image (ξ * ·),
          (((A ×ˢ B) ×ˢ (A ×ˢ B)).filter fun q =>
            q.1.1 + ξ * q.1.2 = z ∧ q.2.1 + ξ * q.2.2 = z).card :=
        Finset.sum_congr rfl hpart
      _ = ((A + B.image (ξ * ·)).biUnion fun z =>
          ((A ×ˢ B) ×ˢ (A ×ˢ B)).filter fun q =>
            q.1.1 + ξ * q.1.2 = z ∧ q.2.1 + ξ * q.2.2 = z).card := by
        rw [Finset.card_biUnion]
        intro z₁ _ z₂ _ hne
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]
        intro q hq₁ hq₂
        simp only [Finset.mem_filter] at hq₁ hq₂
        exact hne (hq₁.2.1.symm.trans hq₂.2.1)
      _ = (((A ×ˢ B) ×ˢ (A ×ˢ B)).filter fun q =>
          q.1.1 + ξ * q.1.2 = q.2.1 + ξ * q.2.2).card := by
        congr 1
        ext ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro ⟨z, _, hmem, h1, h2⟩
          exact ⟨hmem, h1.trans h2.symm⟩
        · rintro ⟨⟨⟨ha₁, hb₁⟩, ⟨ha₂, hb₂⟩⟩, heq⟩
          refine ⟨a₁ + ξ * b₁, ?_, ⟨⟨ha₁, hb₁⟩, ⟨ha₂, hb₂⟩⟩, rfl, heq.symm⟩
          exact Finset.add_mem_add ha₁ (Finset.mem_image_of_mem _ hb₁)
  have hsumE : ∑ ξ ∈ Finset.univ.erase (0 : ZMod p), E ξ ≤
      A.card * B.card * (A.card * B.card + (p - 1)) := by
    have hswap : ∑ ξ ∈ Finset.univ.erase (0 : ZMod p), E ξ =
        ∑ q ∈ (A ×ˢ B) ×ˢ (A ×ˢ B),
          ((Finset.univ.erase (0 : ZMod p)).filter fun ξ =>
            q.1.1 + ξ * q.1.2 = q.2.1 + ξ * q.2.2).card := by
      simp_rw [hE_eq, Finset.card_filter]
      rw [Finset.sum_comm]
    rw [hswap]
    have hterm : ∀ q ∈ (A ×ˢ B) ×ˢ (A ×ˢ B),
        ((Finset.univ.erase (0 : ZMod p)).filter fun ξ =>
          q.1.1 + ξ * q.1.2 = q.2.1 + ξ * q.2.2).card ≤
          if q.1 = q.2 then p - 1 else 1 := by
      intro ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ _
      split_ifs with h
      · exact (Finset.card_filter_le _ _).trans (by rw [card_univ_erase_zero])
      · refine Finset.card_le_one.mpr ?_
        intro ξ₁ h₁ ξ₂ h₂
        simp only [Finset.mem_filter] at h₁ h₂
        by_cases hb : b₁ = b₂
        · subst hb
          have ha : a₁ = a₂ := add_right_cancel h₁.2
          exact (h (Prod.ext ha rfl)).elim
        · have h12 : (ξ₁ - ξ₂) * (b₁ - b₂) = 0 := by
            have e1 : a₁ - a₂ = ξ₁ * (b₂ - b₁) := by linear_combination h₁.2
            have e2 : a₁ - a₂ = ξ₂ * (b₂ - b₁) := by linear_combination h₂.2
            have e3 : ξ₁ * (b₂ - b₁) = ξ₂ * (b₂ - b₁) := e1.symm.trans e2
            linear_combination -e3
          rcases mul_eq_zero.mp h12 with hξ | hb'
          · exact sub_eq_zero.mp hξ
          · exact absurd (sub_eq_zero.mp hb') hb
    calc
      ∑ q ∈ (A ×ˢ B) ×ˢ (A ×ˢ B),
          ((Finset.univ.erase (0 : ZMod p)).filter fun ξ =>
            q.1.1 + ξ * q.1.2 = q.2.1 + ξ * q.2.2).card
        ≤ ∑ q ∈ (A ×ˢ B) ×ˢ (A ×ˢ B), (if q.1 = q.2 then p - 1 else 1) :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ q ∈ (A ×ˢ B) ×ˢ (A ×ˢ B), ((if q.1 = q.2 then p - 1 else 0) + 1) := by
          refine Finset.sum_le_sum fun q _ => ?_
          split_ifs <;> omega
      _ = (∑ q ∈ (A ×ˢ B) ×ˢ (A ×ˢ B), if q.1 = q.2 then p - 1 else 0) +
          ((A ×ˢ B) ×ˢ (A ×ˢ B)).card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      _ = A.card * B.card * (p - 1) + (A.card * B.card) * (A.card * B.card) := by
          congr 1
          · rw [Finset.sum_product]
            have hinner : ∀ x ∈ A ×ˢ B,
                (∑ y ∈ A ×ˢ B, if x = y then p - 1 else 0) = p - 1 := by
              intro x hx
              rw [Finset.sum_ite_eq, if_pos hx]
            rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, Finset.card_product]
          · simp [Finset.card_product]
      _ = A.card * B.card * (A.card * B.card + (p - 1)) := by ring
  have hne : (Finset.univ.erase (0 : ZMod p)).Nonempty := by
    rw [← Finset.card_pos, card_univ_erase_zero]
    exact hp1
  obtain ⟨ξ, hξ_mem, hξ_min⟩ := Finset.exists_min_image _ E hne
  have hξ_ne : ξ ≠ 0 := (Finset.mem_erase.mp hξ_mem).1
  have hE_le : (p - 1) * E ξ ≤ A.card * B.card * (A.card * B.card + (p - 1)) := by
    calc
      (p - 1) * E ξ = ∑ _ ∈ Finset.univ.erase (0 : ZMod p), E ξ := by
        rw [Finset.sum_const, card_univ_erase_zero, smul_eq_mul]
      _ ≤ ∑ η ∈ Finset.univ.erase (0 : ZMod p), E η :=
        Finset.sum_le_sum fun η hη => hξ_min η hη
      _ ≤ A.card * B.card * (A.card * B.card + (p - 1)) := hsumE
  have hcs : (A.card * B.card) ^ 2 ≤ (A + B.image (ξ * ·)).card * E ξ := by
    have hsum_fib : ∑ z ∈ A + B.image (ξ * ·),
        ((A ×ˢ B).filter fun ab => ab.1 + ξ * ab.2 = z).card = A.card * B.card := by
      rw [← Finset.card_biUnion]
      · rw [← Finset.card_product]
        congr 1
        ext ⟨a, b⟩
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro ⟨_, _, h, _⟩; exact h
        · intro ⟨ha, hb⟩
          exact ⟨a + ξ * b, Finset.add_mem_add ha (Finset.mem_image_of_mem _ hb), ⟨ha, hb⟩, rfl⟩
      · intro z₁ _ z₂ _ hne'
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]
        intro ab h1 h2
        simp only [Finset.mem_filter] at h1 h2
        exact hne' (h1.2.symm.trans h2.2)
    have hcs_real : ((A.card * B.card : ℕ) : ℝ) ^ 2 ≤
        ((A + B.image (ξ * ·)).card : ℝ) * (E ξ : ℝ) := by
      rw [← hsum_fib]
      push_cast
      simpa [E] using sq_sum_le_card_mul_sum_sq
        (s := A + B.image (ξ * ·))
        (f := fun z => (((A ×ˢ B).filter fun ab => ab.1 + ξ * ab.2 = z).card : ℝ))
    exact_mod_cast hcs_real
  refine ⟨ξ, hξ_ne, ?_⟩
  have hAB_pos : 0 < A.card * B.card := Nat.mul_pos hA.card_pos hB.card_pos
  have hmul : A.card * B.card * (A.card * B.card * (p - 1)) ≤
      A.card * B.card * ((A + B.image (ξ * ·)).card * (A.card * B.card + (p - 1))) := by
    calc
      A.card * B.card * (A.card * B.card * (p - 1))
        = (A.card * B.card) ^ 2 * (p - 1) := by ring
      _ ≤ ((A + B.image (ξ * ·)).card * E ξ) * (p - 1) :=
          Nat.mul_le_mul_right _ hcs
      _ = (A + B.image (ξ * ·)).card * ((p - 1) * E ξ) := by ring
      _ ≤ (A + B.image (ξ * ·)).card * (A.card * B.card * (A.card * B.card + (p - 1))) :=
          Nat.mul_le_mul_left _ hE_le
      _ = A.card * B.card * ((A + B.image (ξ * ·)).card * (A.card * B.card + (p - 1))) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hAB_pos

/-- Glibichuk–Konyagin Corollary 3.5: for `A, B ⊆ ZMod p` with `A` nonempty, `|B| ≥ 2`, and `a ≠ 0`,
`|A| |B| (p - 1) ≤ |2AB - 2AB + a B² - a B²| (|A| |B| + p - 1)`. -/
lemma gk_cor35 (A B : Finset (ZMod p)) (hA : A.Nonempty) (hB : 2 ≤ B.card)
    (a : ZMod p) (ha : a ≠ 0) :
    A.card * B.card * (p - 1) ≤
      (nsum 2 (A * B) - nsum 2 (A * B) + (B * B).image (a * ·) -
        (B * B).image (a * ·)).card * (A.card * B.card + (p - 1)) := by
  let T : Finset (ZMod p) :=
    nsum 2 (A * B) - nsum 2 (A * B) + (B * B).image (a * ·) - (B * B).image (a * ·)
  have hB_ne : B.Nonempty := Finset.card_pos.mp (by omega)
  have ⟨b₀, hb₀⟩ := hB_ne
  obtain ⟨b₁, hb₁, b₂, hb₂, hb₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
  let Q : Finset (ZMod p) :=
    ((A ×ˢ A) ×ˢ ((B ×ˢ B).filter fun y => y.1 ≠ y.2)).image fun q =>
      (q.1.1 - q.1.2) / (q.2.1 - q.2.2)
  have h0Q : (0 : ZMod p) ∈ Q := by
    obtain ⟨a₀, ha₀⟩ := hA
    refine Finset.mem_image.mpr ⟨((a₀, a₀), (b₁, b₂)), ?_, ?_⟩
    · simp [ha₀, hb₁, hb₂, hb₁₂]
    · simp
  by_cases hQ_all : ∀ ξ : ZMod p, ξ ≠ 0 → ξ ∈ Q
  · obtain ⟨ξ, hξ_ne, hξ_bound⟩ := exists_good_dilate A B hA hB_ne
    have hξQ : ξ ∈ Q := hQ_all ξ hξ_ne
    rcases Finset.mem_image.mp hξQ with ⟨⟨⟨a₁, a₂⟩, ⟨y₁, y₂⟩⟩, hmem, hξ_eq⟩
    simp only [Finset.mem_product, Finset.mem_filter] at hmem
    rcases hmem with ⟨⟨ha₁, ha₂⟩, ⟨⟨hy₁, hy₂⟩, hy₁₂⟩⟩
    have hdy : y₁ - y₂ ≠ 0 := sub_ne_zero.mpr hy₁₂
    have hcard_le : (A + B.image (ξ * ·)).card ≤ T.card := by
      refine Finset.card_le_card_of_injOn (fun z => (y₁ - y₂) * z) ?_ ?_
      · intro z hz
        rcases Finset.mem_add.mp hz with ⟨x, hx, w, hw, rfl⟩
        rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩
        have hval : (y₁ - y₂) * (x + ξ * y) =
            (x * y₁ + a₁ * y) - (x * y₂ + a₂ * y) + a * (b₀ * b₀) - a * (b₀ * b₀) := by
          rw [← hξ_eq]
          have h1 : (y₁ - y₂) * ((a₁ - a₂) / (y₁ - y₂)) = a₁ - a₂ :=
            mul_div_cancel₀ _ hdy
          calc
            (y₁ - y₂) * (x + (a₁ - a₂) / (y₁ - y₂) * y)
              = (y₁ - y₂) * x + ((y₁ - y₂) * ((a₁ - a₂) / (y₁ - y₂))) * y := by ring
            _ = (y₁ - y₂) * x + (a₁ - a₂) * y := by rw [h1]
            _ = (x * y₁ + a₁ * y) - (x * y₂ + a₂ * y) + a * (b₀ * b₀) - a * (b₀ * b₀) := by ring
        dsimp only
        rw [hval]
        refine Finset.sub_mem_sub (Finset.add_mem_add (Finset.sub_mem_sub ?_ ?_) ?_) ?_
        · exact mem_nsum_add (mem_nsum_of_mem (Finset.mul_mem_mul hx hy₁))
            (mem_nsum_of_mem (Finset.mul_mem_mul ha₁ hy))
        · exact mem_nsum_add (mem_nsum_of_mem (Finset.mul_mem_mul hx hy₂))
            (mem_nsum_of_mem (Finset.mul_mem_mul ha₂ hy))
        · exact Finset.mem_image_of_mem _ (Finset.mul_mem_mul hb₀ hb₀)
        · exact Finset.mem_image_of_mem _ (Finset.mul_mem_mul hb₀ hb₀)
      · intro z₁ _ z₂ _ heq
        exact mul_left_cancel₀ hdy heq
    exact hξ_bound.trans (Nat.mul_le_mul_right _ hcard_le)
  · push Not at hQ_all
    obtain ⟨ξ₀, _, hξ₀⟩ := hQ_all
    have hex_k : ∃ k : ℕ, (k : ZMod p) * a ∉ Q := by
      refine ⟨(ξ₀ * a⁻¹).val, ?_⟩
      simpa [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ ha] using hξ₀
    let k := Nat.find hex_k
    have hk_not : (k : ZMod p) * a ∉ Q := Nat.find_spec hex_k
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0] at hk_not
      simp at hk_not
      exact hk_not h0Q
    have hk_prev : ((k - 1 : ℕ) : ZMod p) * a ∈ Q := by
      by_contra hnot
      exact Nat.find_min hex_k (Nat.sub_lt hk_pos Nat.one_pos) hnot
    let ξ : ZMod p := ((k - 1 : ℕ) : ZMod p) * a
    have hξa : ξ + a ∉ Q := by
      have hcast : ξ + a = (k : ZMod p) * a := by
        dsimp [ξ]
        rw [← add_one_mul, ← Nat.cast_add_one, Nat.sub_add_cancel hk_pos]
      rwa [hcast]
    rcases Finset.mem_image.mp hk_prev with ⟨⟨⟨a₁, a₂⟩, ⟨y₁, y₂⟩⟩, hmem, hξ_eq⟩
    simp only [Finset.mem_product, Finset.mem_filter] at hmem
    rcases hmem with ⟨⟨ha₁, ha₂⟩, ⟨⟨hy₁, hy₂⟩, hy₁₂⟩⟩
    have hdy : y₁ - y₂ ≠ 0 := sub_ne_zero.mpr hy₁₂
    have hcard_ge : A.card * B.card ≤ T.card := by
      rw [← Finset.card_product]
      refine Finset.card_le_card_of_injOn
        (fun xy : ZMod p × ZMod p => (y₁ - y₂) * (xy.1 + (ξ + a) * xy.2)) ?_ ?_
      · intro ⟨x, y⟩ hxy
        rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
        have hval : (y₁ - y₂) * (x + (ξ + a) * y) =
            (x * y₁ + a₁ * y) - (x * y₂ + a₂ * y) + a * (y₁ * y) - a * (y₂ * y) := by
          dsimp only [ξ]
          rw [← hξ_eq]
          have h1 : (y₁ - y₂) * ((a₁ - a₂) / (y₁ - y₂)) = a₁ - a₂ :=
            mul_div_cancel₀ _ hdy
          calc
            (y₁ - y₂) * (x + ((a₁ - a₂) / (y₁ - y₂) + a) * y)
              = (y₁ - y₂) * x + ((y₁ - y₂) * ((a₁ - a₂) / (y₁ - y₂))) * y +
                  (y₁ - y₂) * a * y := by ring
            _ = (y₁ - y₂) * x + (a₁ - a₂) * y + (y₁ - y₂) * a * y := by rw [h1]
            _ = (x * y₁ + a₁ * y) - (x * y₂ + a₂ * y) + a * (y₁ * y) - a * (y₂ * y) := by ring
        dsimp only
        rw [hval]
        refine Finset.sub_mem_sub (Finset.add_mem_add (Finset.sub_mem_sub ?_ ?_) ?_) ?_
        · exact mem_nsum_add (mem_nsum_of_mem (Finset.mul_mem_mul hx hy₁))
            (mem_nsum_of_mem (Finset.mul_mem_mul ha₁ hy))
        · exact mem_nsum_add (mem_nsum_of_mem (Finset.mul_mem_mul hx hy₂))
            (mem_nsum_of_mem (Finset.mul_mem_mul ha₂ hy))
        · exact Finset.mem_image_of_mem _ (Finset.mul_mem_mul hy₁ hy)
        · exact Finset.mem_image_of_mem _ (Finset.mul_mem_mul hy₂ hy)
      · intro ⟨x₁, w₁⟩ h₁ ⟨x₂, w₂⟩ h₂ heq
        rcases Finset.mem_product.mp h₁ with ⟨hx₁, hw₁⟩
        rcases Finset.mem_product.mp h₂ with ⟨hx₂, hw₂⟩
        have heq' : x₁ + (ξ + a) * w₁ = x₂ + (ξ + a) * w₂ := mul_left_cancel₀ hdy heq
        by_cases hw : w₁ = w₂
        · subst hw
          exact Prod.ext (add_right_cancel heq') rfl
        · exfalso
          apply hξa
          refine Finset.mem_image.mpr ⟨((x₂, x₁), (w₁, w₂)), ?_, ?_⟩
          · simp [hx₁, hx₂, hw₁, hw₂, hw]
          · have hsub : x₂ - x₁ = (ξ + a) * (w₁ - w₂) := by linear_combination -heq'
            rw [hsub, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hw)]
    calc
      A.card * B.card * (p - 1) ≤ A.card * B.card * (A.card * B.card + (p - 1)) :=
        Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
      _ ≤ T.card * (A.card * B.card + (p - 1)) := Nat.mul_le_mul_right _ hcard_ge

/-- Subset inclusion for Corollary 3.6: `2 X² - 2 X² + X² - X² ⊆ 3 X² - 3 X²`. -/
private lemma cor36_subset (X : Finset (ZMod p)) :
    nsum 2 (X * X) - nsum 2 (X * X) + (X * X).image ((1 : ZMod p) * ·) -
      (X * X).image ((1 : ZMod p) * ·) ⊆ nsum 3 (X * X) - nsum 3 (X * X) := by
  intro z hz
  rcases Finset.mem_sub.mp hz with ⟨w₁, hw₁, c₂, hc₂, rfl⟩
  rcases Finset.mem_add.mp hw₁ with ⟨w₂, hw₂, c₁, hc₁, rfl⟩
  rcases Finset.mem_sub.mp hw₂ with ⟨u, hu, v, hv, rfl⟩
  rcases Finset.mem_image.mp hc₁ with ⟨s₁, hs₁, rfl⟩
  rcases Finset.mem_image.mp hc₂ with ⟨s₂, hs₂, rfl⟩
  have hrew : u - v + 1 * s₁ - 1 * s₂ = (u + s₁) - (v + s₂) := by ring
  rw [hrew]
  exact Finset.sub_mem_sub (mem_nsum_succ hu hs₁) (mem_nsum_succ hv hs₂)

/-- Subset inclusion for Corollary 3.7: if `A₂ = 3 X² - 3 X²` and `x₀ ∈ X`, then
`2 (A₂ * X) - 2 (A₂ * X) + x₀ X² - x₀ X² ⊆ 13 X³ - 13 X³`. -/
private lemma cor37_subset (X : Finset (ZMod p)) {x₀ : ZMod p} (hx₀ : x₀ ∈ X) :
    let A₂ := nsum 3 (X * X) - nsum 3 (X * X)
    nsum 2 (A₂ * X) - nsum 2 (A₂ * X) + (X * X).image (x₀ * ·) -
      (X * X).image (x₀ * ·) ⊆ nsum 13 (X * X * X) - nsum 13 (X * X * X) := by
  intro A₂ z hz
  have hA₂X : ∀ w ∈ A₂ * X, w ∈ nsum 3 (X * X * X) - nsum 3 (X * X * X) := by
    intro w hw
    rcases Finset.mem_mul.mp hw with ⟨a₂, ha₂, x, hx, rfl⟩
    rcases Finset.mem_sub.mp ha₂ with ⟨u, hu, v, hv, rfl⟩
    have hmul_nsum : ∀ {k : ℕ} {t : ZMod p}, t ∈ nsum k (X * X) → t * x ∈ nsum k (X * X * X) := by
      intro k
      induction k with
      | zero =>
        intro t ht
        rw [nsum_zero, mem_singleton] at ht
        subst ht
        simp [nsum_zero]
      | succ k ih =>
        intro t ht
        rw [nsum_succ] at ht
        rcases Finset.mem_add.mp ht with ⟨t₁, ht₁, t₂, ht₂, rfl⟩
        rw [add_mul]
        exact mem_nsum_succ (ih ht₁) (Finset.mul_mem_mul ht₂ hx)
    rw [sub_mul]
    exact Finset.sub_mem_sub (hmul_nsum hu) (hmul_nsum hv)
  have h2A₂X : ∀ w ∈ nsum 2 (A₂ * X), w ∈ nsum 6 (X * X * X) - nsum 6 (X * X * X) := by
    intro w hw
    rw [nsum_succ] at hw
    rcases Finset.mem_add.mp hw with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    rw [nsum_one] at hw₁
    rcases Finset.mem_sub.mp (hA₂X w₁ hw₁) with ⟨u₁, hu₁, v₁, hv₁, rfl⟩
    rcases Finset.mem_sub.mp (hA₂X w₂ hw₂) with ⟨u₂, hu₂, v₂, hv₂, rfl⟩
    have hrew : (u₁ - v₁) + (u₂ - v₂) = (u₁ + u₂) - (v₁ + v₂) := by ring
    rw [hrew]
    exact Finset.sub_mem_sub (mem_nsum_add hu₁ hu₂) (mem_nsum_add hv₁ hv₂)
  rcases Finset.mem_sub.mp hz with ⟨w₁, hw₁, c₂, hc₂, rfl⟩
  rcases Finset.mem_add.mp hw₁ with ⟨w₂, hw₂, c₁, hc₁, rfl⟩
  rcases Finset.mem_sub.mp hw₂ with ⟨p₁, hp₁, p₂, hp₂, rfl⟩
  rcases Finset.mem_sub.mp (h2A₂X p₁ hp₁) with ⟨u₁, hu₁, v₁, hv₁, rfl⟩
  rcases Finset.mem_sub.mp (h2A₂X p₂ hp₂) with ⟨u₂, hu₂, v₂, hv₂, rfl⟩
  rcases Finset.mem_image.mp hc₁ with ⟨s₁, hs₁, rfl⟩
  rcases Finset.mem_image.mp hc₂ with ⟨s₂, hs₂, rfl⟩
  have hx₀s : ∀ {s : ZMod p}, s ∈ X * X → x₀ * s ∈ X * X * X := by
    intro s hs
    rcases Finset.mem_mul.mp hs with ⟨a, ha, b, hb, rfl⟩
    have : x₀ * (a * b) = (x₀ * a) * b := by ring
    rw [this]
    exact Finset.mul_mem_mul (Finset.mul_mem_mul hx₀ ha) hb
  have hrew : (u₁ - v₁) - (u₂ - v₂) + x₀ * s₁ - x₀ * s₂ =
      ((u₁ + v₂) + x₀ * s₁) - ((v₁ + u₂) + x₀ * s₂) := by ring
  rw [hrew]
  exact Finset.sub_mem_sub
    (mem_nsum_succ (mem_nsum_add hu₁ hv₂) (hx₀s hs₁))
    (mem_nsum_succ (mem_nsum_add hv₁ hu₂) (hx₀s hs₂))

/-- Combined expansion + Ruzsa bound: if `13 < p`, `2 ≤ |X|`, and `2 * (p - 1) ≤ |X|³`,
then `U = 26 X³` satisfies `(p - 1) * |X| ≤ 2 * |U|²`. -/
lemma expansion_ruzsa_bound (X : Finset (ZMod p)) (hp13 : 13 < p)
    (hX2 : 2 ≤ X.card) (hX3 : 2 * (p - 1) ≤ X.card ^ 3) :
    (p - 1) * X.card ≤ 2 * (nsum 26 (X * X * X)).card ^ 2 := by
  have hp1 : 0 < p - 1 := by omega
  have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x₁, hx₁, x₂, hx₂, hx₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < X.card)
  obtain ⟨x₀, hx₀, hx₀_ne⟩ : ∃ x₀ ∈ X, x₀ ≠ 0 := by
    by_cases h1 : x₁ = 0
    · exact ⟨x₂, hx₂, fun h2 => hx₁₂ (h1.trans h2.symm)⟩
    · exact ⟨x₁, hx₁, h1⟩
  let A₂ := nsum 3 (X * X) - nsum 3 (X * X)
  let Z := nsum 13 (X * X * X)
  let A₃ := Z - Z
  have hA₂_raw : X.card * X.card * (p - 1) ≤ A₂.card * (X.card * X.card + (p - 1)) := by
    have h := gk_cor35 X X hXne hX2 1 one_ne_zero
    exact h.trans (Nat.mul_le_mul_right _ (Finset.card_le_card (cor36_subset X)))
  have hA₂_low : min (X.card * X.card) (p - 1) ≤ 2 * A₂.card := by
    by_cases hle : X.card * X.card ≤ p - 1
    · rw [min_eq_left hle]
      have h1 : X.card * X.card * (p - 1) ≤ (2 * A₂.card) * (p - 1) := by
        calc
          X.card * X.card * (p - 1) ≤ A₂.card * (X.card * X.card + (p - 1)) := hA₂_raw
          _ ≤ A₂.card * ((p - 1) + (p - 1)) := Nat.mul_le_mul_left _ (Nat.add_le_add_right hle _)
          _ = (2 * A₂.card) * (p - 1) := by ring
      exact Nat.le_of_mul_le_mul_right h1 hp1
    · push Not at hle
      rw [min_eq_right hle.le]
      have hXsq_pos : 0 < X.card * X.card := Nat.mul_pos (by omega) (by omega)
      have h1 : (p - 1) * (X.card * X.card) ≤ (2 * A₂.card) * (X.card * X.card) := by
        calc
          (p - 1) * (X.card * X.card) = X.card * X.card * (p - 1) := by ring
          _ ≤ A₂.card * (X.card * X.card + (p - 1)) := hA₂_raw
          _ ≤ A₂.card * (X.card * X.card + X.card * X.card) :=
              Nat.mul_le_mul_left _ (Nat.add_le_add_left hle.le _)
          _ = (2 * A₂.card) * (X.card * X.card) := by ring
      exact Nat.le_of_mul_le_mul_right h1 hXsq_pos
  have hA₂X_ge : p - 1 ≤ A₂.card * X.card := by
    have h2 : 2 * (p - 1) ≤ 2 * (A₂.card * X.card) := by
      have hmin : 2 * (p - 1) ≤ min (X.card * X.card) (p - 1) * X.card := by
        rcases le_total (X.card * X.card) (p - 1) with hle | hle
        · rw [min_eq_left hle]
          calc
            2 * (p - 1) ≤ X.card ^ 3 := hX3
            _ = X.card * X.card * X.card := by ring
        · rw [min_eq_right hle]
          have h := Nat.mul_le_mul_left (p - 1) hX2
          linarith
      calc
        2 * (p - 1) ≤ min (X.card * X.card) (p - 1) * X.card := hmin
        _ ≤ (2 * A₂.card) * X.card := Nat.mul_le_mul_right _ hA₂_low
        _ = 2 * (A₂.card * X.card) := by ring
    omega
  have hA₂_ne : A₂.Nonempty := by
    rw [← Finset.card_pos]
    by_contra h0
    have h0' : A₂.card = 0 := by omega
    rw [h0', zero_mul] at hA₂X_ge
    omega
  have hA₃_raw : A₂.card * X.card * (p - 1) ≤ A₃.card * (A₂.card * X.card + (p - 1)) := by
    have h := gk_cor35 A₂ X hA₂_ne hX2 x₀ hx₀_ne
    exact h.trans (Nat.mul_le_mul_right _ (Finset.card_le_card (cor37_subset X hx₀)))
  have hA₃_low : p - 1 ≤ 2 * A₃.card := by
    have hpos : 0 < A₂.card * X.card := Nat.lt_of_lt_of_le hp1 hA₂X_ge
    have h1 : (p - 1) * (A₂.card * X.card) ≤ (2 * A₃.card) * (A₂.card * X.card) := by
      calc
        (p - 1) * (A₂.card * X.card) = A₂.card * X.card * (p - 1) := by ring
        _ ≤ A₃.card * (A₂.card * X.card + (p - 1)) := hA₃_raw
        _ ≤ A₃.card * (A₂.card * X.card + A₂.card * X.card) :=
            Nat.mul_le_mul_left _ (Nat.add_le_add_left hA₂X_ge _)
        _ = (2 * A₃.card) * (A₂.card * X.card) := by ring
    exact Nat.le_of_mul_le_mul_right h1 hpos
  have h13_ne : (13 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 13 := (ZMod.natCast_eq_zero_iff 13 p).mp h0
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  have hXZ : X.card ≤ Z.card := by
    refine Finset.card_le_card_of_injOn (fun x => (13 : ZMod p) * (x₀ * x₀ * x)) ?_ ?_
    · intro x hx
      have hmem3 : x₀ * x₀ * x ∈ X * X * X :=
        Finset.mul_mem_mul (Finset.mul_mem_mul hx₀ hx₀) hx
      have hsmul : (13 : ZMod p) * (x₀ * x₀ * x) = 13 • (x₀ * x₀ * x) := by
        simp [nsmul_eq_mul]
      dsimp only
      rw [hsmul]
      exact nsmul_mem_nsum 13 hmem3
    · intro a _ b _ heq
      have hcoef : (13 : ZMod p) * (x₀ * x₀) ≠ 0 :=
        mul_ne_zero h13_ne (mul_ne_zero hx₀_ne hx₀_ne)
      have heq' : (13 : ZMod p) * (x₀ * x₀) * a = (13 : ZMod p) * (x₀ * x₀) * b := by
        linear_combination heq
      exact mul_left_cancel₀ hcoef heq'
  have hruzsa : A₃.card * Z.card ≤ (Z + Z).card * (Z + Z).card :=
    Finset.ruzsa_triangle_inequality_sub_add_add Z Z Z
  have hZZ : Z + Z = nsum 26 (X * X * X) := nsum_add_eq 13 13 (X * X * X)
  rw [hZZ] at hruzsa
  calc
    (p - 1) * X.card ≤ (2 * A₃.card) * Z.card := Nat.mul_le_mul hA₃_low hXZ
    _ = 2 * (A₃.card * Z.card) := by ring
    _ ≤ 2 * ((nsum 26 (X * X * X)).card * (nsum 26 (X * X * X)).card) :=
        Nat.mul_le_mul_left 2 hruzsa
    _ = 2 * (nsum 26 (X * X * X)).card ^ 2 := by ring

end Expansion

/-! ### Section 3: Bilinear exponential sum covering on `ZMod p` -/

section Bilinear

variable {p : ℕ} [Fact p.Prime]

/-- Standard additive character `z ↦ exp(2πi z / p)` on `ZMod p`. -/
private noncomputable def eChar (z : ZMod p) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (z.val : ℂ) / (p : ℂ))

private lemma eChar_zero : eChar (p := p) 0 = 1 := by
  simp [eChar]

private lemma eChar_natCast (n : ℕ) :
    eChar (p := p) (n : ZMod p) =
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (p : ℂ)) := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  unfold eChar
  rw [ZMod.val_natCast]
  have hdiv : (n : ℕ) = (n % p) + p * (n / p) := (Nat.mod_add_div n p).symm
  have hcast : ((n : ℂ) / (p : ℂ)) = ((n % p : ℕ) : ℂ) / (p : ℂ) + ((n / p : ℕ) : ℂ) := by
    have : (n : ℂ) = ((n % p : ℕ) : ℂ) + (p : ℂ) * ((n / p : ℕ) : ℂ) := by exact_mod_cast hdiv
    rw [this, add_div, mul_div_cancel_left₀ _ hp]
  have hexp : 2 * Real.pi * Complex.I * (n : ℂ) / (p : ℂ) =
      2 * Real.pi * Complex.I * ((n % p : ℕ) : ℂ) / (p : ℂ) +
        ((n / p : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    calc
      2 * Real.pi * Complex.I * (n : ℂ) / (p : ℂ)
        = (2 * Real.pi * Complex.I) * ((n : ℂ) / (p : ℂ)) := by ring
      _ = (2 * Real.pi * Complex.I) * (((n % p : ℕ) : ℂ) / (p : ℂ) + ((n / p : ℕ) : ℂ)) := by
          rw [hcast]
      _ = 2 * Real.pi * Complex.I * ((n % p : ℕ) : ℂ) / (p : ℂ) +
          ((n / p : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by ring
  rw [hexp, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

private lemma eChar_add (x y : ZMod p) : eChar (x + y) = eChar x * eChar y := by
  have hx : ((x.val : ℕ) : ZMod p) = x := ZMod.natCast_zmod_val x
  have hy : ((y.val : ℕ) : ZMod p) = y := ZMod.natCast_zmod_val y
  conv_lhs => rw [← hx, ← hy, ← Nat.cast_add]
  rw [eChar_natCast]
  unfold eChar
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma eChar_neg (x : ZMod p) : eChar (-x) = star (eChar x) := by
  have hmul : eChar x * eChar (-x) = 1 := by
    rw [← eChar_add, add_neg_cancel, eChar_zero]
  have hnorm : eChar x * star (eChar x) = 1 := by
    unfold eChar
    rw [Complex.star_def, ← Complex.exp_conj]
    have hconj : (starRingEnd ℂ) (2 * ↑Real.pi * Complex.I * (x.val : ℂ) / (p : ℂ)) =
        -(2 * ↑Real.pi * Complex.I * (x.val : ℂ) / (p : ℂ)) := by
      simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast, map_ofNat]
      ring
    rw [hconj, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hne : eChar x ≠ 0 := Complex.exp_ne_zero _
  exact mul_left_cancel₀ hne (hmul.trans hnorm.symm)

omit [Fact p.Prime] in
private lemma eChar_norm (x : ZMod p) : ‖eChar x‖ = 1 := by
  unfold eChar
  have h : 2 * (Real.pi : ℂ) * Complex.I * (x.val : ℂ) / (p : ℂ) =
      ((2 * Real.pi * (x.val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma eChar_ne_one {a : ZMod p} (ha : a ≠ 0) : eChar a ≠ 1 := by
  unfold eChar
  rw [ne_eq, Complex.exp_eq_one_iff]
  rintro ⟨k, hk⟩
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hcoef : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hpi) hI
  have h1 : (2 * (Real.pi : ℂ) * Complex.I) * ((a.val : ℂ) / (p : ℂ)) =
      (2 * (Real.pi : ℂ) * Complex.I) * (k : ℂ) := by
    calc
      (2 * (Real.pi : ℂ) * Complex.I) * ((a.val : ℂ) / (p : ℂ))
        = 2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (p : ℂ) := by ring
      _ = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
      _ = (2 * (Real.pi : ℂ) * Complex.I) * (k : ℂ) := by ring
  have h2 : (a.val : ℂ) / (p : ℂ) = (k : ℂ) := mul_left_cancel₀ hcoef h1
  have h3 : (a.val : ℂ) = (k : ℂ) * (p : ℂ) := (div_eq_iff hp).mp h2
  have h4 : (a.val : ℤ) = k * (p : ℤ) := by exact_mod_cast h3
  have ha_pos : 0 < a.val := Nat.pos_of_ne_zero (fun h => ha ((ZMod.val_eq_zero a).mp h))
  have ha_lt : a.val < p := a.val_lt
  have hk_pos : 0 < k := by nlinarith
  have hk_lt : k < 1 := by nlinarith
  omega

private lemma sum_eChar_mul (a : ZMod p) :
    ∑ x : ZMod p, eChar (a * x) = if a = 0 then (p : ℂ) else 0 := by
  split_ifs with ha
  · subst ha
    simp [eChar_zero, ZMod.card]
  · have hshift : eChar a * (∑ x : ZMod p, eChar (a * x)) = ∑ x : ZMod p, eChar (a * x) := by
      rw [Finset.mul_sum]
      calc
        ∑ x : ZMod p, eChar a * eChar (a * x)
          = ∑ x : ZMod p, eChar (a * (x + 1)) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [← eChar_add]; congr 1; ring
        _ = ∑ x : ZMod p, eChar (a * x) :=
              Fintype.sum_bijective (fun x : ZMod p => x + 1)
                ⟨fun _ _ h => add_right_cancel h, fun y => ⟨y - 1, sub_add_cancel y 1⟩⟩
                _ _ (fun _ => rfl)
    have hzero : (eChar a - 1) * (∑ x : ZMod p, eChar (a * x)) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr (eChar_ne_one ha))

/-- Vinogradov bilinear exponential sum bound on `ZMod p`: for `a ≠ 0`,
`‖∑ x ∈ U, ∑ y ∈ U, eChar (a * x * y)‖² ≤ p * |U|²`. -/
lemma vinogradov_bilinear (U : Finset (ZMod p)) {a : ZMod p} (ha : a ≠ 0) :
    ‖∑ x ∈ U, ∑ y ∈ U, eChar (a * x * y)‖ ^ 2 ≤ (p : ℝ) * (U.card : ℝ) ^ 2 := by
  let f : ZMod p → ℂ := fun x => ∑ y ∈ U, eChar (a * x * y)
  have hcs : ‖∑ x ∈ U, f x‖ ^ 2 ≤ (U.card : ℝ) * ∑ x ∈ U, ‖f x‖ ^ 2 := by
    calc
      ‖∑ x ∈ U, f x‖ ^ 2 ≤ (∑ x ∈ U, ‖f x‖) ^ 2 := by
        gcongr
        exact norm_sum_le U f
      _ ≤ (U.card : ℝ) * ∑ x ∈ U, ‖f x‖ ^ 2 :=
        sq_sum_le_card_mul_sum_sq
  have hfull : ∑ x ∈ U, ‖f x‖ ^ 2 ≤ ∑ x : ZMod p, ‖f x‖ ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg (fun x => sq_nonneg ‖f x‖)
  have hparseval : (∑ x : ZMod p, ((‖f x‖ ^ 2 : ℝ) : ℂ)) = (p : ℂ) * (U.card : ℂ) := by
    have hnorm_sq : ∀ x : ZMod p, ((‖f x‖ ^ 2 : ℝ) : ℂ) =
        ∑ y₁ ∈ U, ∑ y₂ ∈ U, eChar (a * (y₁ - y₂) * x) := by
      intro x
      rw [Complex.ofReal_pow, ← Complex.mul_conj']
      simp only [f, map_sum]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y₂ _ => ?_
      rw [← Complex.star_def, ← eChar_neg, ← eChar_add]
      congr 1; ring
    simp_rw [hnorm_sq]
    rw [Finset.sum_comm]
    calc
      ∑ y₁ ∈ U, ∑ x : ZMod p, ∑ y₂ ∈ U, eChar (a * (y₁ - y₂) * x)
        = ∑ y₁ ∈ U, ∑ y₂ ∈ U, ∑ x : ZMod p, eChar (a * (y₁ - y₂) * x) := by
            refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_comm
      _ = ∑ y₁ ∈ U, ∑ y₂ ∈ U, (if a * (y₁ - y₂) = 0 then (p : ℂ) else 0) := by
            refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ =>
              sum_eChar_mul (a * (y₁ - y₂))
      _ = ∑ y₁ ∈ U, ∑ y₂ ∈ U, (if y₁ = y₂ then (p : ℂ) else 0) := by
            refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
            have hiff : a * (y₁ - y₂) = 0 ↔ y₁ = y₂ := by
              rw [mul_eq_zero, sub_eq_zero]
              simp [ha]
            simp [hiff]
      _ = ∑ _ ∈ U, (p : ℂ) := by
            refine Finset.sum_congr rfl fun y₁ hy₁ => ?_
            rw [Finset.sum_ite_eq, if_pos hy₁]
      _ = (p : ℂ) * (U.card : ℂ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hparseval_real : ∑ x : ZMod p, ‖f x‖ ^ 2 = (p : ℝ) * (U.card : ℝ) := by
    have hre := congrArg Complex.re hparseval
    rw [Complex.re_sum] at hre
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.natCast_re,
      Complex.natCast_im, mul_zero, sub_zero] at hre
    exact hre
  calc
    ‖∑ x ∈ U, f x‖ ^ 2 ≤ (U.card : ℝ) * ∑ x ∈ U, ‖f x‖ ^ 2 := hcs
    _ ≤ (U.card : ℝ) * ∑ x : ZMod p, ‖f x‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hfull (Nat.cast_nonneg _)
    _ = (U.card : ℝ) * ((p : ℝ) * (U.card : ℝ)) := by rw [hparseval_real]
    _ = (p : ℝ) * (U.card : ℝ) ^ 2 := by ring

/-- Covering lemma: if `p⁵ < |U|⁸`, then `8 (U * U) = ZMod p`. -/
lemma vinogradov_cover8 (U : Finset (ZMod p)) (hU : p ^ 5 < U.card ^ 8) (c : ZMod p) :
    c ∈ nsum 8 (U * U) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := by
    have : 0 < U.card := by
      by_contra h0
      have h0' : U.card = 0 := by omega
      rw [h0'] at hU
      simp at hU
    exact Nat.cast_pos.mpr this
  let T : ZMod p → ℂ := fun a => ∑ x ∈ U, ∑ y ∈ U, eChar (a * x * y)
  let dom : Finset (Fin 8 → ZMod p × ZMod p) :=
    Fintype.piFinset (fun _ : Fin 8 => U ×ˢ U)
  have hT_pow : ∀ a : ZMod p,
      T a ^ 8 = ∑ g ∈ dom, eChar (a * ∑ i : Fin 8, (g i).1 * (g i).2) := by
    intro a
    have hT_prod : T a = ∑ xy ∈ U ×ˢ U, eChar (a * (xy.1 * xy.2)) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      congr 1; ring
    rw [hT_prod]
    calc
      (∑ xy ∈ U ×ˢ U, eChar (a * (xy.1 * xy.2))) ^ 8
        = ∏ _ : Fin 8, ∑ xy ∈ U ×ˢ U, eChar (a * (xy.1 * xy.2)) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = ∑ g ∈ dom, ∏ i : Fin 8, eChar (a * ((g i).1 * (g i).2)) := by
            simpa [dom] using (Finset.prod_univ_sum (fun (_ : Fin 8) => U ×ˢ U)
              (fun _ xy => eChar (a * (xy.1 * xy.2))))
      _ = ∑ g ∈ dom, eChar (a * ∑ i : Fin 8, (g i).1 * (g i).2) := by
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [Finset.mul_sum]
            have hprod_e : ∀ (s : Finset (Fin 8)) (h : Fin 8 → ZMod p),
                ∏ i ∈ s, eChar (h i) = eChar (∑ i ∈ s, h i) := by
              intro s h
              induction s using Finset.induction_on with
              | empty => simp [eChar_zero]
              | insert j s hj ih =>
                rw [Finset.prod_insert hj, Finset.sum_insert hj, eChar_add, ih]
            exact hprod_e Finset.univ (fun i => a * ((g i).1 * (g i).2))
  have horth : ∑ a : ZMod p, eChar (-a * c) * T a ^ 8 =
      (p : ℂ) * ((dom.filter fun g => ∑ i : Fin 8, (g i).1 * (g i).2 = c).card : ℂ) := by
    have hrew : ∑ a : ZMod p, eChar (-a * c) * T a ^ 8 =
        ∑ g ∈ dom, ∑ a : ZMod p, eChar (-a * c) * eChar (a * ∑ i : Fin 8, (g i).1 * (g i).2) := by
      simp_rw [hT_pow, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hrew]
    calc
      ∑ g ∈ dom, ∑ a : ZMod p, eChar (-a * c) * eChar (a * ∑ i : Fin 8, (g i).1 * (g i).2)
        = ∑ g ∈ dom, ∑ a : ZMod p, eChar (((∑ i : Fin 8, (g i).1 * (g i).2) - c) * a) := by
            refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun a _ => ?_
            rw [← eChar_add]; congr 1; ring
      _ = ∑ g ∈ dom, (if (∑ i : Fin 8, (g i).1 * (g i).2) - c = 0 then (p : ℂ) else 0) := by
            refine Finset.sum_congr rfl fun g _ => sum_eChar_mul _
      _ = (p : ℂ) * ((dom.filter fun g => ∑ i : Fin 8, (g i).1 * (g i).2 = c).card : ℂ) := by
            simp_rw [sub_eq_zero]
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  by_contra hnot
  have hfilt_empty : (dom.filter fun g => ∑ i : Fin 8, (g i).1 * (g i).2 = c).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro g hg heq
    apply hnot
    rw [← heq]
    refine sum_fin_mem_nsum (fun i => (g i).1 * (g i).2) fun i => ?_
    have hi : g i ∈ U ×ˢ U := Fintype.mem_piFinset.mp hg i
    rcases Finset.mem_product.mp hi with ⟨h1, h2⟩
    exact Finset.mul_mem_mul h1 h2
  rw [hfilt_empty, Nat.cast_zero, mul_zero] at horth
  have hsplit : eChar (-(0 : ZMod p) * c) * T 0 ^ 8 +
      ∑ a ∈ Finset.univ.erase (0 : ZMod p), eChar (-a * c) * T a ^ 8 = 0 := by
    have h := Finset.add_sum_erase Finset.univ
      (fun a : ZMod p => eChar (-a * c) * T a ^ 8) (Finset.mem_univ (0 : ZMod p))
    exact h.trans horth
  have hT0 : T 0 = (U.card : ℂ) ^ 2 := by
    simp [T, eChar_zero, sq]
  have hmain : (U.card : ℝ) ^ 16 ≤
      ∑ a ∈ Finset.univ.erase (0 : ZMod p), ‖T a‖ ^ 8 := by
    have h1 : eChar (-(0 : ZMod p) * c) * T 0 ^ 8 =
        -(∑ a ∈ Finset.univ.erase (0 : ZMod p), eChar (-a * c) * T a ^ 8) :=
      eq_neg_of_add_eq_zero_left hsplit
    have hnorm1 : ‖eChar (-(0 : ZMod p) * c) * T 0 ^ 8‖ = (U.card : ℝ) ^ 16 := by
      simp [eChar_zero, hT0, norm_pow, ← pow_mul]
    rw [← hnorm1, h1, norm_neg]
    calc
      ‖∑ a ∈ Finset.univ.erase (0 : ZMod p), eChar (-a * c) * T a ^ 8‖
        ≤ ∑ a ∈ Finset.univ.erase (0 : ZMod p), ‖eChar (-a * c) * T a ^ 8‖ :=
          norm_sum_le _ _
      _ = ∑ a ∈ Finset.univ.erase (0 : ZMod p), ‖T a‖ ^ 8 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [norm_mul, eChar_norm, one_mul, norm_pow]
  have hbound : ∑ a ∈ Finset.univ.erase (0 : ZMod p), ‖T a‖ ^ 8 ≤
      ((p - 1 : ℕ) : ℝ) * ((p : ℝ) * (U.card : ℝ) ^ 2) ^ 4 := by
    calc
      ∑ a ∈ Finset.univ.erase (0 : ZMod p), ‖T a‖ ^ 8
        ≤ ∑ _ ∈ Finset.univ.erase (0 : ZMod p), ((p : ℝ) * (U.card : ℝ) ^ 2) ^ 4 := by
          refine Finset.sum_le_sum fun a ha => ?_
          have ha_ne : a ≠ 0 := (Finset.mem_erase.mp ha).1
          have hpow : ‖T a‖ ^ 8 = (‖T a‖ ^ 2) ^ 4 := by ring
          rw [hpow]
          exact pow_le_pow_left₀ (sq_nonneg _) (vinogradov_bilinear U ha_ne) 4
      _ = ((p - 1 : ℕ) : ℝ) * ((p : ℝ) * (U.card : ℝ) ^ 2) ^ 4 := by
          rw [Finset.sum_const, card_univ_erase_zero, nsmul_eq_mul]
  have hp1_lt : ((p - 1 : ℕ) : ℝ) < (p : ℝ) := by
    exact_mod_cast Nat.sub_lt (Fact.out : p.Prime).pos Nat.one_pos
  have hstrict : (U.card : ℝ) ^ 16 < (p : ℝ) ^ 5 * (U.card : ℝ) ^ 8 := by
    calc
      (U.card : ℝ) ^ 16 ≤ ((p - 1 : ℕ) : ℝ) * ((p : ℝ) * (U.card : ℝ) ^ 2) ^ 4 :=
        hmain.trans hbound
      _ < (p : ℝ) * ((p : ℝ) * (U.card : ℝ) ^ 2) ^ 4 :=
        mul_lt_mul_of_pos_right hp1_lt (by positivity)
      _ = (p : ℝ) ^ 5 * (U.card : ℝ) ^ 8 := by ring
  have hfinal : (U.card : ℝ) ^ 8 < (p : ℝ) ^ 5 := by
    nlinarith [pow_pos hU_pos 8]
  have hU_real : (p : ℝ) ^ 5 < (U.card : ℝ) ^ 8 := by exact_mod_cast hU
  linarith

end Bilinear

/-! ### Section 4: Prime-reciprocal set `X` and Chebyshev prime counting -/

section Primes

/-- The finite set of primes in `(M / 8, M]`. -/
def primeWindow (M : ℕ) : Finset ℕ :=
  (Finset.Icc (M / 8 + 1) M).filter Nat.Prime

/-- Chebyshev lower bound on `|primeWindow M|`: eventually `M / (3 log M) ≤ |primeWindow M|`. -/
lemma eventually_card_primeWindow :
    ∀ᶠ M : ℕ in atTop, (M : ℝ) / (3 * Real.log (M : ℝ)) ≤ ((primeWindow M).card : ℝ) := by
  have hlog_o : (fun M : ℕ => Real.log ((M : ℝ) + 1)) =o[atTop] (fun M : ℕ => (M : ℝ)) := by
    have h1 : (fun x : ℝ => Real.log (x + 1)) =o[atTop] (fun x : ℝ => x) := by
      have h0 : (fun x : ℝ => Real.log x) =o[atTop] (fun x : ℝ => x) := by
        simpa [Real.rpow_one] using isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)
      have hshift : (fun x : ℝ => x + 1) =O[atTop] (fun x : ℝ => x) := by
        rw [Asymptotics.isBigO_iff]
        refine ⟨2, ?_⟩
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)]
        linarith
      have hcomp : Tendsto (fun x : ℝ => x + 1) atTop atTop :=
        tendsto_atTop_add_const_right atTop 1 tendsto_id
      exact (h0.comp_tendsto hcomp).trans_isBigO hshift
    exact h1.comp_tendsto tendsto_natCast_atTop_atTop
  have hsqrt_o : (fun M : ℕ => Real.sqrt (M : ℝ) * Real.log (M : ℝ)) =o[atTop]
      (fun M : ℕ => (M : ℝ)) := by
    have h1 : (fun x : ℝ => Real.log x) =o[atTop] (fun x : ℝ => x ^ ((1 : ℝ) / 2)) :=
      isLittleO_log_rpow_atTop (by norm_num)
    have h2 : (fun x : ℝ => Real.sqrt x * Real.log x) =o[atTop] (fun x : ℝ => x) := by
      rw [Asymptotics.isLittleO_iff] at h1 ⊢
      intro c hc
      filter_upwards [h1 hc, eventually_ge_atTop (1 : ℝ)] with x hx hx1
      have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx1
      rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg x) hlogx),
        Real.norm_of_nonneg (by linarith)]
      rw [Real.norm_of_nonneg hlogx, Real.norm_of_nonneg (by positivity)] at hx
      calc
        Real.sqrt x * Real.log x ≤ Real.sqrt x * (c * x ^ ((1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg x)
        _ = c * (Real.sqrt x * Real.sqrt x) := by rw [← Real.sqrt_eq_rpow]; ring
        _ = c * x := by rw [Real.mul_self_sqrt (by linarith)]
    exact h2.comp_tendsto tendsto_natCast_atTop_atTop
  have hlog2 : (1 : ℝ) / 2 < (3 * Real.log 2) / 4 := by
    have := Real.log_two_gt_d9
    linarith
  have hsmall1 := hlog_o.bound (show (0 : ℝ) < 1 / 24 by norm_num)
  have hsmall2 := hsqrt_o.bound (show (0 : ℝ) < 1 / 48 by norm_num)
  filter_upwards [hsmall1, hsmall2, eventually_ge_atTop 64] with M hM1 hM2 hM64
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  have htheta_low : (M : ℝ) * Real.log 2 - Real.log ((M : ℝ) + 1) -
      2 * Real.sqrt (M : ℝ) * Real.log (M : ℝ) ≤ Chebyshev.theta (M : ℝ) :=
    Chebyshev.theta_ge M
  have htheta_low_end : Chebyshev.theta ((M / 8 : ℕ) : ℝ) ≤ (Real.log 2 / 4) * (M : ℝ) := by
    have hle : ((M / 8 : ℕ) : ℝ) ≤ (M : ℝ) / 8 := by
      have : (M / 8) * 8 ≤ M := Nat.div_mul_le_self M 8
      have hcast : ((M / 8 : ℕ) : ℝ) * 8 ≤ (M : ℝ) := by exact_mod_cast this
      linarith
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      have : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [this, Real.log_pow]; ring
    calc
      Chebyshev.theta ((M / 8 : ℕ) : ℝ) ≤ Real.log 4 * ((M / 8 : ℕ) : ℝ) :=
        Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg _)
      _ ≤ Real.log 4 * ((M : ℝ) / 8) :=
        mul_le_mul_of_nonneg_left hle (Real.log_nonneg (by norm_num))
      _ = (Real.log 2 / 4) * (M : ℝ) := by rw [hlog4]; ring
  have htheta_window : Chebyshev.theta (M : ℝ) - Chebyshev.theta ((M / 8 : ℕ) : ℝ) ≤
      ((primeWindow M).card : ℝ) * Real.log (M : ℝ) := by
    rw [Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc,
      Nat.floor_natCast, Nat.floor_natCast]
    have hsplit : Finset.Icc 0 M = Finset.Icc 0 (M / 8) ∪ Finset.Icc (M / 8 + 1) M := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Icc 0 (M / 8)) (Finset.Icc (M / 8 + 1) M) := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      simp only [Finset.mem_Icc] at h1 h2
      omega
    rw [hsplit, Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hdisj),
      add_sub_cancel_left]
    calc
      ∑ n ∈ (Finset.Icc (M / 8 + 1) M).filter Nat.Prime, Real.log (n : ℝ)
        ≤ ∑ _ ∈ primeWindow M, Real.log (M : ℝ) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hle : n ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
            have hpos : 0 < n := (Finset.mem_filter.mp hn).2.pos
            exact Real.log_le_log (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr hle)
      _ = ((primeWindow M).card : ℝ) * Real.log (M : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have h1' : Real.log ((M : ℝ) + 1) ≤ (1 / 24) * (M : ℝ) := by
    rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith)),
      Real.norm_of_nonneg hM_pos.le] at hM1
    exact hM1
  have h2' : Real.sqrt (M : ℝ) * Real.log (M : ℝ) ≤ (1 / 48) * (M : ℝ) := by
    rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hlogM_pos.le),
      Real.norm_of_nonneg hM_pos.le] at hM2
    exact hM2
  have hM_log2 : (M : ℝ) / 2 < (3 * Real.log 2 / 4) * (M : ℝ) := by nlinarith
  have hcomb : (M : ℝ) / 3 ≤ ((primeWindow M).card : ℝ) * Real.log (M : ℝ) := by
    linarith
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- Injectivity of `S ↦ ∑ q ∈ S, (q : ZMod p)⁻¹` on `r`-subsets of `primeWindow M` whenever
`M < p` and `r * M^(2*r) < p`. -/
lemma injOn_primeWindow_powersetCard {p M r : ℕ} [Fact p.Prime]
    (hM_pos : 0 < M) (hMp : M < p) (hrM : r * M ^ (2 * r) < p) :
    ((primeWindow M).powersetCard r : Set (Finset ℕ)).InjOn
      (fun S : Finset ℕ => ∑ q ∈ S, (q : ZMod p)⁻¹) := by
  intro S₁ hS₁ S₂ hS₂ heq
  dsimp only at heq
  rw [Finset.mem_coe, Finset.mem_powersetCard] at hS₁ hS₂
  rcases hS₁ with ⟨hS₁_sub, hS₁_card⟩
  rcases hS₂ with ⟨hS₂_sub, hS₂_card⟩
  have hprime : ∀ q ∈ S₁ ∪ S₂, q.Prime ∧ q ≤ M := by
    intro q hq
    have hmem : q ∈ primeWindow M := by
      rcases Finset.mem_union.mp hq with h | h
      · exact hS₁_sub h
      · exact hS₂_sub h
    rcases Finset.mem_filter.mp hmem with ⟨hIcc, hqP⟩
    exact ⟨hqP, (Finset.mem_Icc.mp hIcc).2⟩
  let Q : ℕ := ∏ q ∈ S₁ ∪ S₂, q
  have hQ_le : Q ≤ M ^ (2 * r) := by
    have hcard_u : (S₁ ∪ S₂).card ≤ 2 * r := by
      calc
        (S₁ ∪ S₂).card ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
        _ = 2 * r := by omega
    calc
      Q = ∏ q ∈ S₁ ∪ S₂, q := rfl
      _ ≤ ∏ _ ∈ S₁ ∪ S₂, M := Finset.prod_le_prod' fun q hq => (hprime q hq).2
      _ = M ^ (S₁ ∪ S₂).card := by rw [Finset.prod_const]
      _ ≤ M ^ (2 * r) := Nat.pow_le_pow_right hM_pos hcard_u
  have hdvd_Q : ∀ {S : Finset ℕ}, S ⊆ S₁ ∪ S₂ → ∀ q ∈ S, q ∣ Q := by
    intro S hsub q hq
    exact Finset.dvd_prod_of_mem _ (hsub hq)
  have hmul_sum : ∀ {S : Finset ℕ}, S ⊆ S₁ ∪ S₂ →
      (Q : ZMod p) * (∑ q ∈ S, (q : ZMod p)⁻¹) = ((∑ q ∈ S, Q / q : ℕ) : ZMod p) := by
    intro S hsub
    rw [Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hqP := (hprime q (hsub hq)).1
    have hq_lt : q < p := (hprime q (hsub hq)).2.trans_lt hMp
    have hq_ne : (q : ZMod p) ≠ 0 := by
      intro h0
      have := Nat.le_of_dvd hqP.pos ((ZMod.natCast_eq_zero_iff q p).mp h0)
      omega
    have hdiv : q * (Q / q) = Q := Nat.mul_div_cancel' (hdvd_Q hsub q hq)
    have hdiv_z : (q : ZMod p) * ((Q / q : ℕ) : ZMod p) = (Q : ZMod p) := by
      rw [← Nat.cast_mul, hdiv]
    calc
      (Q : ZMod p) * (q : ZMod p)⁻¹
        = ((q : ZMod p) * ((Q / q : ℕ) : ZMod p)) * (q : ZMod p)⁻¹ := by rw [hdiv_z]
      _ = ((Q / q : ℕ) : ZMod p) * ((q : ZMod p) * (q : ZMod p)⁻¹) := by ring
      _ = ((Q / q : ℕ) : ZMod p) := by rw [mul_inv_cancel₀ hq_ne, mul_one]
  have hcast_eq : ((∑ q ∈ S₁, Q / q : ℕ) : ZMod p) = ((∑ q ∈ S₂, Q / q : ℕ) : ZMod p) := by
    rw [← hmul_sum Finset.subset_union_left, ← hmul_sum Finset.subset_union_right, heq]
  have hsum_lt : ∀ {S : Finset ℕ}, S.card = r → ∑ q ∈ S, Q / q < p := by
    intro S hSc
    calc
      ∑ q ∈ S, Q / q ≤ ∑ _ ∈ S, Q := Finset.sum_le_sum fun q _ => Nat.div_le_self Q q
      _ = r * Q := by rw [Finset.sum_const, hSc, smul_eq_mul]
      _ ≤ r * M ^ (2 * r) := Nat.mul_le_mul_left r hQ_le
      _ < p := hrM
  have hnat_eq : ∑ q ∈ S₁, Q / q = ∑ q ∈ S₂, Q / q := by
    have h1 := congrArg ZMod.val hcast_eq
    rw [ZMod.val_natCast_of_lt (hsum_lt hS₁_card),
      ZMod.val_natCast_of_lt (hsum_lt hS₂_card)] at h1
    exact h1
  have hsub_both : ∀ (A B : Finset ℕ), A ⊆ S₁ ∪ S₂ → B ⊆ S₁ ∪ S₂ →
      ∑ q ∈ A, Q / q = ∑ q ∈ B, Q / q → A ⊆ B := by
    intro A B hAsub hBsub heqAB q₀ hq₀A
    by_contra hq₀B
    have hq₀P : q₀.Prime := (hprime q₀ (hAsub hq₀A)).1
    have hdvd_other : ∀ q ∈ S₁ ∪ S₂, q ≠ q₀ → q₀ ∣ Q / q := by
      intro q hq hne
      have hq_prod : q * (∏ t ∈ (S₁ ∪ S₂).erase q, t) = Q :=
        Finset.mul_prod_erase (S₁ ∪ S₂) id hq
      have hq_pos : 0 < q := (hprime q hq).1.pos
      have hdiv_eq : Q / q = ∏ t ∈ (S₁ ∪ S₂).erase q, t := by
        rw [← hq_prod, Nat.mul_div_cancel_left _ hq_pos]
      rw [hdiv_eq]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hne.symm, hAsub hq₀A⟩)
    have hdvd_B : q₀ ∣ ∑ q ∈ B, Q / q :=
      Finset.dvd_sum fun q hq => hdvd_other q (hBsub hq) (fun h => hq₀B (h ▸ hq))
    have hdvd_A_erase : q₀ ∣ ∑ q ∈ A.erase q₀, Q / q :=
      Finset.dvd_sum fun q hq =>
        hdvd_other q (hAsub (Finset.mem_of_mem_erase hq)) (Finset.ne_of_mem_erase hq)
    have hsplitA : ∑ q ∈ A, Q / q = Q / q₀ + ∑ q ∈ A.erase q₀, Q / q :=
      (Finset.add_sum_erase A (fun q => Q / q) hq₀A).symm
    have hdvd_self : q₀ ∣ Q / q₀ := by
      rw [← heqAB, hsplitA] at hdvd_B
      exact (Nat.dvd_add_left hdvd_A_erase).mp hdvd_B
    have hQ_div : Q / q₀ = ∏ t ∈ (S₁ ∪ S₂).erase q₀, t := by
      have hq_prod : q₀ * (∏ t ∈ (S₁ ∪ S₂).erase q₀, t) = Q :=
        Finset.mul_prod_erase (S₁ ∪ S₂) id (hAsub hq₀A)
      rw [← hq_prod, Nat.mul_div_cancel_left _ hq₀P.pos]
    rw [hQ_div] at hdvd_self
    obtain ⟨t, ht_mem, ht_dvd⟩ := hq₀P.prime.dvd_finsetProd_iff _ |>.mp hdvd_self
    have ht_ne : t ≠ q₀ := Finset.ne_of_mem_erase ht_mem
    have htP : t.Prime := (hprime t (Finset.mem_of_mem_erase ht_mem)).1
    exact ht_ne ((Nat.prime_dvd_prime_iff_eq hq₀P htP).mp ht_dvd).symm
  exact Finset.Subset.antisymm
    (hsub_both S₁ S₂ Finset.subset_union_left Finset.subset_union_right hnat_eq)
    (hsub_both S₂ S₁ Finset.subset_union_right Finset.subset_union_left hnat_eq.symm)

end Primes

/-! ### Section 5: Main Theorem (Erdős Problem #1180 / JSP-000985) -/

/-- **Erdős Problem #1180 (JSP-000985).** For every `ε > 0`, there exists a constant `C : ℕ`
such that for all primes `p` and all residues `a : ZMod p`, `a` is the sum of at most `C`
modular inverses of integers `n` with `1 ≤ n ≤ p^ε` and `n.Coprime p`. -/
theorem erdos_1180 : ∀ ε : ℝ, 0 < ε → ∃ C : ℕ, ∀ p : ℕ, p.Prime → ∀ a : ZMod p,
    ∃ s : Multiset ℕ, s.card ≤ C ∧ Represents ε p a s := by
  intro ε hε
  let δ : ℝ := min (ε / 6) (1 / 20)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_le_eps : δ ≤ ε / 6 := min_le_left _ _
  have hδ_le_20 : δ ≤ 1 / 20 := min_le_right _ _
  let r : ℕ := ⌈(2 / 5 : ℝ) / δ⌉₊
  have hr_ge : (2 / 5 : ℝ) / δ ≤ (r : ℝ) := Nat.le_ceil _
  have hr_lt : (r : ℝ) < (2 / 5 : ℝ) / δ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hrδ_low : (2 / 5 : ℝ) ≤ (r : ℝ) * δ := by
    have := mul_le_mul_of_nonneg_right hr_ge hδ_pos.le
    rwa [div_mul_cancel₀ _ hδ_pos.ne'] at this
  have hrδ_high : (r : ℝ) * δ ≤ 9 / 20 := by
    have h1 : (r : ℝ) * δ < ((2 / 5 : ℝ) / δ + 1) * δ :=
      mul_lt_mul_of_pos_right hr_lt hδ_pos
    rw [add_mul, div_mul_cancel₀ _ hδ_pos.ne', one_mul] at h1
    linarith
  have hr_pos : 0 < r := by
    have : (0 : ℝ) < (r : ℝ) := lt_of_lt_of_le (by positivity) hr_ge
    exact_mod_cast this
  let M_of : ℕ → ℕ := fun p => ⌊(p : ℝ) ^ δ⌋₊
  have hM_tendsto : Tendsto M_of atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop hδ_pos).comp tendsto_natCast_atTop_atTop)
  have h_ev_pw : ∀ᶠ p : ℕ in atTop,
      (M_of p : ℝ) / (3 * Real.log (M_of p : ℝ)) ≤ ((primeWindow (M_of p)).card : ℝ) :=
    hM_tendsto.eventually eventually_card_primeWindow
  have h_ev_rM : ∀ᶠ p : ℕ in atTop, r * (M_of p) ^ (2 * r) < p := by
    have hpow_big : ∀ᶠ p : ℕ in atTop, (2 * (r : ℝ) + 1) ≤ (p : ℝ) ^ ((1 : ℝ) / 10) :=
      ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).comp
        tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (2 * (r : ℝ) + 1))
    filter_upwards [hpow_big, eventually_ge_atTop 2] with p hp_b hp2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
    have hM_le : (M_of p : ℝ) ≤ (p : ℝ) ^ δ := Nat.floor_le (by positivity)
    have hpow : (M_of p : ℝ) ^ (2 * r) ≤ (p : ℝ) ^ ((9 : ℝ) / 10) := by
      calc
        (M_of p : ℝ) ^ (2 * r) ≤ ((p : ℝ) ^ δ) ^ (2 * r) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hM_le _
        _ = (p : ℝ) ^ (δ * ((2 * r : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast ((p : ℝ) ^ δ), ← Real.rpow_mul hp_pos.le]
        _ ≤ (p : ℝ) ^ ((9 : ℝ) / 10) := by
          apply Real.rpow_le_rpow_of_exponent_le hp1
          push_cast; linarith
    have h1 : (r : ℝ) * (M_of p : ℝ) ^ (2 * r) < (p : ℝ) := by
      calc
        (r : ℝ) * (M_of p : ℝ) ^ (2 * r) ≤ (r : ℝ) * (p : ℝ) ^ ((9 : ℝ) / 10) :=
          mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
        _ < (2 * (r : ℝ) + 1) * (p : ℝ) ^ ((9 : ℝ) / 10) :=
          mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ ≤ (p : ℝ) ^ ((1 : ℝ) / 10) * (p : ℝ) ^ ((9 : ℝ) / 10) :=
          mul_le_mul_of_nonneg_right hp_b (by positivity)
        _ = (p : ℝ) ^ ((1 : ℝ) / 10 + 9 / 10) := (Real.rpow_add hp_pos _ _).symm
        _ = (p : ℝ) := by norm_num
    exact_mod_cast h1
  have h_ev_card : ∀ᶠ p : ℕ in atTop,
      (p : ℝ) ^ ((7 : ℝ) / 20) ≤ (((primeWindow (M_of p)).card.choose r : ℕ) : ℝ) := by
    have hlog_o : (fun x : ℝ => Real.log x ^ r) =o[atTop] (fun x : ℝ => x ^ ((1 : ℝ) / 20)) := by
      have h0 := isLittleO_log_rpow_atTop (show (0 : ℝ) < (1 : ℝ) / (20 * (r : ℝ)) by positivity)
      have hpow := h0.pow hr_pos
      refine hpow.congr' EventuallyEq.rfl ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      rw [← Real.rpow_natCast (x ^ ((1 : ℝ) / (20 * (r : ℝ)))), ← Real.rpow_mul (by linarith)]
      congr 1
      have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr_pos.ne'
      field_simp
    have hconst_pos : (0 : ℝ) < (1 : ℝ) / ((r.factorial : ℝ) * (12 : ℝ) ^ r) := by positivity
    have hb := (hlog_o.comp_tendsto tendsto_natCast_atTop_atTop).bound hconst_pos
    have hpw_big : ∀ᶠ p : ℕ in atTop, 2 * r ≤ (primeWindow (M_of p)).card := by
      have hlog1 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).comp_tendsto
        (tendsto_natCast_atTop_atTop.comp hM_tendsto)
      have hb1 := hlog1.bound (show (0 : ℝ) < 1 / (6 * (2 * r + 1 : ℝ)) by positivity)
      filter_upwards [h_ev_pw, hb1, hM_tendsto.eventually (eventually_ge_atTop 4)] with p hpw hlb hM4
      dsimp only [Function.comp_apply] at hlb
      have hMpos : (0 : ℝ) < (M_of p : ℝ) := by positivity
      have hlogM : 0 < Real.log (M_of p : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < M_of p))
      rw [Real.norm_of_nonneg hlogM.le, Real.rpow_one, Real.norm_of_nonneg hMpos.le] at hlb
      have hmul : 6 * (2 * (r : ℝ) + 1) * Real.log (M_of p : ℝ) ≤ (M_of p : ℝ) := by
        have hpos : (0 : ℝ) < 6 * (2 * (r : ℝ) + 1) := by positivity
        have h2 := mul_le_mul_of_nonneg_left hlb hpos.le
        have h3 : 6 * (2 * (r : ℝ) + 1) * (1 / (6 * (2 * (r : ℝ) + 1)) * (M_of p : ℝ)) =
            (M_of p : ℝ) := by field_simp
        linarith
      have h1 : (2 * r : ℝ) ≤ (M_of p : ℝ) / (3 * Real.log (M_of p : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      exact_mod_cast h1.trans hpw
    filter_upwards [h_ev_pw, hpw_big, hb,
      hM_tendsto.eventually (eventually_ge_atTop 4), eventually_ge_atTop 16] with
        p hpw hpw2r hlb hM4 hp16
    dsimp only [Function.comp_apply] at hlb
    have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
    have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
    have hM_ge : (p : ℝ) ^ δ / 2 ≤ (M_of p : ℝ) := by
      have h1 : (p : ℝ) ^ δ - 1 < (M_of p : ℝ) := Nat.sub_one_lt_floor _
      have h2 : (2 : ℝ) ≤ (p : ℝ) ^ δ := by
        have h3 : (4 : ℝ) ≤ (M_of p : ℝ) := by exact_mod_cast hM4
        have h4 : (M_of p : ℝ) ≤ (p : ℝ) ^ δ := Nat.floor_le (by positivity)
        linarith
      linarith
    have hM_le_p : (M_of p : ℝ) ≤ (p : ℝ) := by
      have h1 : (M_of p : ℝ) ≤ (p : ℝ) ^ δ := Nat.floor_le (by positivity)
      have h2 : (p : ℝ) ^ δ ≤ (p : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
      simpa [Real.rpow_one] using h1.trans h2
    have hlogM_le : Real.log (M_of p : ℝ) ≤ Real.log (p : ℝ) :=
      Real.log_le_log (by positivity) hM_le_p
    have hlogM_pos : 0 < Real.log (M_of p : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < M_of p))
    let n := (primeWindow (M_of p)).card
    have hchoose_nat : (n - r) ^ r ≤ n.choose r * r.factorial := by
      rw [mul_comm (n.choose r), ← Nat.descFactorial_eq_factorial_mul_choose]
      have hdesc : ∀ k : ℕ, (n - k) ^ k ≤ n.descFactorial k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Nat.descFactorial_succ]
          calc
            (n - (k + 1)) ^ (k + 1) = (n - (k + 1)) * (n - (k + 1)) ^ k := by
              rw [pow_succ']
            _ ≤ (n - k) * (n - k) ^ k :=
              Nat.mul_le_mul (Nat.sub_le_sub_left (Nat.le_succ k) n)
                (Nat.pow_le_pow_left (Nat.sub_le_sub_left (Nat.le_succ k) n) k)
            _ ≤ (n - k) * n.descFactorial k := Nat.mul_le_mul_left _ ih
      exact hdesc r
    have hnr_ge : (n : ℝ) / 2 ≤ ((n - r : ℕ) : ℝ) := by
      have h1 : 2 * r ≤ n := hpw2r
      have h2 : (n : ℝ) ≤ 2 * ((n - r : ℕ) : ℝ) := by
        have : n ≤ 2 * (n - r) := by omega
        exact_mod_cast this
      linarith
    have hchoose_real : ((n : ℝ) / 2) ^ r / (r.factorial : ℝ) ≤ (n.choose r : ℝ) := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos r))]
      calc
        ((n : ℝ) / 2) ^ r ≤ ((n - r : ℕ) : ℝ) ^ r :=
          pow_le_pow_left₀ (by positivity) hnr_ge r
        _ ≤ (n.choose r : ℝ) * (r.factorial : ℝ) := by exact_mod_cast hchoose_nat
    have hn_ge : (p : ℝ) ^ δ / (6 * Real.log (p : ℝ)) ≤ (n : ℝ) := by
      calc
        (p : ℝ) ^ δ / (6 * Real.log (p : ℝ))
          = ((p : ℝ) ^ δ / 2) / (3 * Real.log (p : ℝ)) := by ring
        _ ≤ (M_of p : ℝ) / (3 * Real.log (M_of p : ℝ)) := by
            gcongr
        _ ≤ (n : ℝ) := hpw
    have hpow_ge : (p : ℝ) ^ ((2 : ℝ) / 5) / ((12 : ℝ) ^ r * Real.log (p : ℝ) ^ r) ≤
        ((n : ℝ) / 2) ^ r := by
      have h1 : (p : ℝ) ^ δ / (12 * Real.log (p : ℝ)) ≤ (n : ℝ) / 2 := by
        calc
          (p : ℝ) ^ δ / (12 * Real.log (p : ℝ))
            = ((p : ℝ) ^ δ / (6 * Real.log (p : ℝ))) / 2 := by ring
          _ ≤ (n : ℝ) / 2 := by linarith
      calc
        (p : ℝ) ^ ((2 : ℝ) / 5) / ((12 : ℝ) ^ r * Real.log (p : ℝ) ^ r)
          ≤ (p : ℝ) ^ ((r : ℝ) * δ) / ((12 : ℝ) ^ r * Real.log (p : ℝ) ^ r) := by
            gcongr
        _ = ((p : ℝ) ^ δ / (12 * Real.log (p : ℝ))) ^ r := by
            rw [div_pow, mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ δ),
              ← Real.rpow_mul hp_pos.le, mul_comm]
        _ ≤ ((n : ℝ) / 2) ^ r := pow_le_pow_left₀ (by positivity) h1 r
    have hlb' : Real.log (p : ℝ) ^ r ≤
        (1 / ((r.factorial : ℝ) * (12 : ℝ) ^ r)) * (p : ℝ) ^ ((1 : ℝ) / 20) := by
      rw [Real.norm_of_nonneg (pow_nonneg hlogp_pos.le r),
        Real.norm_of_nonneg (Real.rpow_nonneg hp_pos.le _)] at hlb
      exact hlb
    have hfinal_div : (p : ℝ) ^ ((7 : ℝ) / 20) ≤
        (p : ℝ) ^ ((2 : ℝ) / 5) / ((r.factorial : ℝ) * ((12 : ℝ) ^ r * Real.log (p : ℝ) ^ r)) := by
      rw [le_div_iff₀ (by positivity)]
      have hsplit : (p : ℝ) ^ ((2 : ℝ) / 5) =
          (p : ℝ) ^ ((7 : ℝ) / 20) * (p : ℝ) ^ ((1 : ℝ) / 20) := by
        rw [← Real.rpow_add hp_pos]; norm_num
      rw [hsplit]
      have h2 : (r.factorial : ℝ) * ((12 : ℝ) ^ r * Real.log (p : ℝ) ^ r) ≤
          (p : ℝ) ^ ((1 : ℝ) / 20) := by
        have hpos : (0 : ℝ) < (r.factorial : ℝ) * (12 : ℝ) ^ r := by positivity
        have h3 := mul_le_mul_of_nonneg_left hlb' hpos.le
        have h4 : (r.factorial : ℝ) * (12 : ℝ) ^ r *
            (1 / ((r.factorial : ℝ) * (12 : ℝ) ^ r) * (p : ℝ) ^ ((1 : ℝ) / 20)) =
            (p : ℝ) ^ ((1 : ℝ) / 20) := by field_simp
        linarith
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    calc
      (p : ℝ) ^ ((7 : ℝ) / 20)
        ≤ (p : ℝ) ^ ((2 : ℝ) / 5) / ((r.factorial : ℝ) * ((12 : ℝ) ^ r * Real.log (p : ℝ) ^ r)) :=
          hfinal_div
      _ = ((p : ℝ) ^ ((2 : ℝ) / 5) / ((12 : ℝ) ^ r * Real.log (p : ℝ) ^ r)) /
            (r.factorial : ℝ) := by ring
      _ ≤ ((n : ℝ) / 2) ^ r / (r.factorial : ℝ) :=
          div_le_div_of_nonneg_right hpow_ge (Nat.cast_nonneg _)
      _ ≤ (n.choose r : ℝ) := hchoose_real
  have h_ev_pows : ∀ᶠ p : ℕ in atTop,
      13 < p ∧ 0 < M_of p ∧ M_of p < p ∧
      (2 : ℝ) ≤ (p : ℝ) ^ ((7 : ℝ) / 20) ∧
      2 * (p : ℝ) ≤ (p : ℝ) ^ ((21 : ℝ) / 20) ∧
      256 * (p : ℝ) < (p : ℝ) ^ ((7 : ℝ) / 5) := by
    have h1 : ∀ᶠ p : ℕ in atTop, (2 : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / 20) :=
      ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 20 by norm_num)).comp
        tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2)
    have h2 : ∀ᶠ p : ℕ in atTop, (257 : ℝ) ≤ (p : ℝ) ^ ((2 : ℝ) / 5) :=
      ((tendsto_rpow_atTop (show (0 : ℝ) < 2 / 5 by norm_num)).comp
        tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 257)
    filter_upwards [h1, h2, hM_tendsto.eventually (eventually_ge_atTop 1),
      eventually_ge_atTop 16] with p hp1 hp2 hM1 hp16
    have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
    have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
    refine ⟨by omega, by omega, ?_, ?_, ?_, ?_⟩
    · have hM_lt : (M_of p : ℝ) < (p : ℝ) := by
        calc
          (M_of p : ℝ) ≤ (p : ℝ) ^ δ := Nat.floor_le (by positivity)
          _ < (p : ℝ) ^ (1 : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (by omega : 1 < p)) (by linarith)
          _ = (p : ℝ) := Real.rpow_one _
      exact_mod_cast hM_lt
    · calc
        (2 : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / 20) := hp1
        _ ≤ (p : ℝ) ^ ((7 : ℝ) / 20) := Real.rpow_le_rpow_of_exponent_le hp_ge1 (by norm_num)
    · calc
        2 * (p : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / 20) * (p : ℝ) ^ (1 : ℝ) := by
          rw [Real.rpow_one]
          exact mul_le_mul_of_nonneg_right hp1 hp_pos.le
        _ = (p : ℝ) ^ ((21 : ℝ) / 20) := by rw [← Real.rpow_add hp_pos]; norm_num
    · calc
        256 * (p : ℝ) < 257 * (p : ℝ) := by linarith
        _ ≤ (p : ℝ) ^ ((2 : ℝ) / 5) * (p : ℝ) ^ (1 : ℝ) := by
          rw [Real.rpow_one]
          exact mul_le_mul_of_nonneg_right hp2 hp_pos.le
        _ = (p : ℝ) ^ ((7 : ℝ) / 5) := by rw [← Real.rpow_add hp_pos]; norm_num
  have h_ev_all := h_ev_rM.and (h_ev_card.and h_ev_pows)
  rw [Filter.eventually_atTop] at h_ev_all
  obtain ⟨P₀, hP₀⟩ := h_ev_all
  refine ⟨max P₀ (5408 * r ^ 6), fun p hp a => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  by_cases hbig : P₀ ≤ p
  · obtain ⟨hrM, hcard_choose, hp13, hM_pos, hMp, h2le, h2p_le, h256p_lt⟩ := hP₀ p hbig
    let M := M_of p
    let ℱ := (primeWindow M).powersetCard r
    let X : Finset (ZMod p) := ℱ.image (fun S : Finset ℕ => ∑ q ∈ S, (q : ZMod p)⁻¹)
    have hX_card : X.card = (primeWindow M).card.choose r := by
      rw [Finset.card_image_of_injOn (injOn_primeWindow_powersetCard hM_pos hMp hrM),
        Finset.card_powersetCard]
    have hX_low : (p : ℝ) ^ ((7 : ℝ) / 20) ≤ (X.card : ℝ) := by
      rwa [hX_card]
    have hX2 : 2 ≤ X.card := by
      have : (2 : ℝ) ≤ (X.card : ℝ) := h2le.trans hX_low
      exact_mod_cast this
    have hX3 : 2 * (p - 1) ≤ X.card ^ 3 := by
      have h1 : 2 * (p : ℝ) ≤ (X.card : ℝ) ^ 3 := by
        calc
          2 * (p : ℝ) ≤ (p : ℝ) ^ ((21 : ℝ) / 20) := h2p_le
          _ = ((p : ℝ) ^ ((7 : ℝ) / 20)) ^ 3 := by
            rw [← Real.rpow_natCast ((p : ℝ) ^ ((7 : ℝ) / 20)),
              ← Real.rpow_mul (Nat.cast_nonneg p)]; norm_num
          _ ≤ (X.card : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hX_low 3
      have h2 : 2 * p ≤ X.card ^ 3 := by exact_mod_cast h1
      omega
    have hX4 : 256 * p < X.card ^ 4 := by
      have h1 : 256 * (p : ℝ) < (X.card : ℝ) ^ 4 := by
        calc
          256 * (p : ℝ) < (p : ℝ) ^ ((7 : ℝ) / 5) := h256p_lt
          _ = ((p : ℝ) ^ ((7 : ℝ) / 20)) ^ 4 := by
            rw [← Real.rpow_natCast ((p : ℝ) ^ ((7 : ℝ) / 20)),
              ← Real.rpow_mul (Nat.cast_nonneg p)]; norm_num
          _ ≤ (X.card : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) hX_low 4
      exact_mod_cast h1
    have hU_exists : ∃ U : Finset (ZMod p), U = nsum 26 (X * X * X) := ⟨_, rfl⟩
    rcases hU_exists with ⟨U, hU_eq⟩
    have hruzsa : (p - 1) * X.card ≤ 2 * U.card ^ 2 := by
      rw [hU_eq]
      exact expansion_ruzsa_bound X hp13 hX2 hX3
    have hU8 : p ^ 5 < U.card ^ 8 := by
      have hp_half : p ≤ 2 * (p - 1) := by omega
      have h1 : p ^ 4 * X.card ^ 4 ≤ 256 * U.card ^ 8 := by
        calc
          p ^ 4 * X.card ^ 4 ≤ (2 * (p - 1)) ^ 4 * X.card ^ 4 :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp_half 4)
          _ = 16 * ((p - 1) * X.card) ^ 4 := by ring
          _ ≤ 16 * (2 * U.card ^ 2) ^ 4 :=
            Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hruzsa 4)
          _ = 256 * U.card ^ 8 := by ring
      have h2 : 256 * p ^ 5 < 256 * U.card ^ 8 := by
        calc
          256 * p ^ 5 = p ^ 4 * (256 * p) := by ring
          _ < p ^ 4 * X.card ^ 4 :=
            Nat.mul_lt_mul_of_pos_left hX4 (pow_pos hp.pos 4)
          _ ≤ 256 * U.card ^ 8 := h1
      omega
    have ha_mem : a ∈ nsum 8 (U * U) := vinogradov_cover8 U hU8 a
    have hX_rep : ∀ x ∈ X, InvRep p ((p : ℝ) ^ δ) r x := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨S, hS, rfl⟩
      rcases Finset.mem_powersetCard.mp hS with ⟨hS_sub, hS_card⟩
      refine ⟨S.val, by simp [hS_card], ?_, rfl⟩
      intro q hq
      have hq_pw : q ∈ primeWindow M := hS_sub hq
      rcases Finset.mem_filter.mp hq_pw with ⟨hIcc, hqP⟩
      have hq_le_M : q ≤ M := (Finset.mem_Icc.mp hIcc).2
      have hq_lt_p : q < p := hq_le_M.trans_lt hMp
      refine ⟨hqP.one_lt.le, ?_, ?_⟩
      · exact (Nat.cast_le.mpr hq_le_M).trans (Nat.floor_le (by positivity))
      · exact (hp.coprime_iff_not_dvd.mpr
          (Nat.not_dvd_of_pos_of_lt hqP.pos hq_lt_p)).symm
    have hX2_rep : ∀ z ∈ X * X, InvRep p ((p : ℝ) ^ δ * (p : ℝ) ^ δ) (r * r) z :=
      fun z hz => invRep_mul_finset hX_rep hX_rep hz
    have hX3_rep : ∀ z ∈ X * X * X,
        InvRep p (((p : ℝ) ^ δ * (p : ℝ) ^ δ) * (p : ℝ) ^ δ) ((r * r) * r) z :=
      fun z hz => invRep_mul_finset hX2_rep hX_rep hz
    have hU_rep : ∀ u ∈ U,
        InvRep p (((p : ℝ) ^ δ * (p : ℝ) ^ δ) * (p : ℝ) ^ δ) (26 * ((r * r) * r)) u := by
      rw [hU_eq]
      exact fun u hu => invRep_nsum hX3_rep hu
    have hUU_rep : ∀ w ∈ U * U,
        InvRep p ((((p : ℝ) ^ δ * (p : ℝ) ^ δ) * (p : ℝ) ^ δ) *
          (((p : ℝ) ^ δ * (p : ℝ) ^ δ) * (p : ℝ) ^ δ))
          ((26 * ((r * r) * r)) * (26 * ((r * r) * r))) w :=
      fun w hw => invRep_mul_finset hU_rep hU_rep hw
    have ha_rep := invRep_nsum hUU_rep ha_mem
    have hB_le : ((((p : ℝ) ^ δ * (p : ℝ) ^ δ) * (p : ℝ) ^ δ) *
        (((p : ℝ) ^ δ * (p : ℝ) ^ δ) * (p : ℝ) ^ δ)) ≤ (p : ℝ) ^ ε := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
      have h6 : ((((p : ℝ) ^ δ * (p : ℝ) ^ δ) * (p : ℝ) ^ δ) *
          (((p : ℝ) ^ δ * (p : ℝ) ^ δ) * (p : ℝ) ^ δ)) = (p : ℝ) ^ (6 * δ) := by
        rw [← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]
        congr 1; ring
      rw [h6]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_lt.le) (by linarith)
    have hcount_eq : 8 * ((26 * ((r * r) * r)) * (26 * ((r * r) * r))) = 5408 * r ^ 6 := by ring
    have ha_final : InvRep p ((p : ℝ) ^ ε) (max P₀ (5408 * r ^ 6)) a :=
      invRep_mono hB_le (by rw [hcount_eq]; exact le_max_right _ _) ha_rep
    rcases ha_final with ⟨s, hsc, hsm, hss⟩
    exact ⟨s, hsc, hsm, hss⟩
  · push Not at hbig
    refine ⟨Multiset.replicate a.val 1, ?_, ?_, ?_⟩
    · simp only [Multiset.card_replicate]
      exact (a.val_lt.trans hbig).le.trans (le_max_left _ _)
    · intro n hn
      rw [Multiset.mem_replicate] at hn
      rcases hn with ⟨_, rfl⟩
      refine ⟨le_rfl, ?_, Nat.coprime_one_left p⟩
      exact_mod_cast Real.one_le_rpow (by exact_mod_cast hp.one_lt.le) hε.le
    · simp [Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul]

end JSP985
