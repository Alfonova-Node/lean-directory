import Poc.Amm

open Poc.Amm in
theorem Poc.Amm.addLiq_removeLiq_le_deposit (p : Pool) (a0 a1 : Nat)
    (hempty : p.shares = 0 → p.r0 = 0 ∧ p.r1 = 0) :
    (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1 ≤ a0 ∧
      (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2 ≤ a1 := by
  by_cases hs : p.shares = 0
  · obtain ⟨h0, h1⟩ := hempty hs
    simp only [addLiq, hs, ite_true, h0, h1, removeLiq, Nat.min_self]
    constructor
    · by_cases hm0 : Nat.sqrt (a0 * a1) = 0
      · simp [hm0]
      · simp [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hm0)]
    · by_cases hm0 : Nat.sqrt (a0 * a1) = 0
      · simp [hm0]
      · simp [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hm0)]
  · simp only [addLiq, hs, ite_false, removeLiq]
    have hmin : min (min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1))
        (p.shares + min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1))
        = min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) :=
      Nat.min_eq_left (Nat.le_add_left _ _)
    rw [hmin]
    constructor
    · apply Nat.div_le_of_le_mul
      have hle0 : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1)
          ≤ a0 * p.shares / p.r0 := Nat.min_le_left _ _
      have hmul : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * p.r0
          ≤ a0 * p.shares :=
        Nat.le_trans (Nat.mul_le_mul_right _ hle0)
          (Nat.div_mul_le_self (a0 * p.shares) p.r0)
      calc min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * (p.r0 + a0)
          = min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * p.r0
            + min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * a0 := Nat.mul_add _ _ _
        _ ≤ a0 * p.shares
            + min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * a0 :=
              Nat.add_le_add_right hmul _
        _ = a0 * p.shares
            + a0 * min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) := by
              rw [Nat.mul_comm _ a0]
        _ = a0 * (p.shares
            + min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1)) := by
              rw [Nat.mul_add]
        _ = (p.shares
            + min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1)) * a0 := by
              rw [Nat.mul_comm]
    · apply Nat.div_le_of_le_mul
      have hle1 : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1)
          ≤ a1 * p.shares / p.r1 := Nat.min_le_right _ _
      have hmul : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * p.r1
          ≤ a1 * p.shares :=
        Nat.le_trans (Nat.mul_le_mul_right _ hle1)
          (Nat.div_mul_le_self (a1 * p.shares) p.r1)
      calc min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * (p.r1 + a1)
          = min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * p.r1
            + min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * a1 := Nat.mul_add _ _ _
        _ ≤ a1 * p.shares
            + min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * a1 :=
              Nat.add_le_add_right hmul _
        _ = a1 * p.shares
            + a1 * min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) := by
              rw [Nat.mul_comm _ a1]
        _ = a1 * (p.shares
            + min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1)) := by
              rw [Nat.mul_add]
        _ = (p.shares
            + min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1)) * a1 := by
              rw [Nat.mul_comm]
