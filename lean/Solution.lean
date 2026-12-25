module

public import E36.Main
public import E36.MainMore

/-!
# Solution: resource independence of the log-negativity entangling capacity (OQM E36)

The theorem `E36.resourceIndependence` of `Challenge.lean` is proved in `E36/Main.lean`, and the 28
theorems of version 2 (`E36.capacityValue`, `E36.factorization`, `E36.diamondIdentity`,
`E36.sdpCharacterization` and the others) are proved in `E36/MainMore.lean`, from the definitions
of `E36/Defs.lean`, which are those of `Challenge.lean`. Comparator checks that the statements and
the definitions they use agree, and that the proofs use no axioms other than `propext`,
`Quot.sound` and `Classical.choice`.
-/
