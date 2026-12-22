import CarryBits.Main
import CarryBits.PolyMain

/-! Prints the definitions behind the theorems, and their axioms. -/

open CarryBits

#check (carry_theorem : CarryStatement)
#check (entropy_theorem : EntropyStatement)
#check (attained_theorem : AttainedStatement)
#check (sections_theorem : SectionsStatement)
#print law
#print LogConcave
#print EndpointLaw
#print Admissible
#print IsSumOfBits
#print CarryStatement
#print entropy
#print h
#print Z
#print EntropyStatement
#print AttainedStatement
#print SectionsStatement
#print axioms carry_theorem
#print axioms entropy_theorem
#print axioms attained_theorem
#print axioms sections_theorem
