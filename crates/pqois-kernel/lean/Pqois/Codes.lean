import Pqois.Packed
/-! The programs and maps of the library, as the chain reads them: constructors and numerals alone. -/
namespace Pq

def clearCode : Impl := ctor_nf% clear
def batchedCode : Impl := ctor_nf% batched
def hallCode : Impl := ctor_nf% hall
def sealedCode : Impl := ctor_nf% «sealed»
def attestedCode : Impl := ctor_nf% attested
def shieldedCode : Impl := ctor_nf% shielded
def wordyCode : Impl := ctor_nf% wordy
def wordyToClearCode : Rewrite := ctor_nf% wordyToClear
def ladenCode : Impl := ctor_nf% laden
def packedCode : Impl := ctor_nf% packed
def flippedCode : Impl := ctor_nf% flipped
def ladenToPackedCode : Rewrite := ctor_nf% ladenToPacked
def packedToFlippedCode : Rewrite := ctor_nf% packedToFlipped
def openlyCode : Checker := ctor_nf% openly
def askingCode : Checker := ctor_nf% asking
def credulousCode : Checker := ctor_nf% credulous
def deadCode : Impl := ctor_nf% dead
def mintingCode : Impl := ctor_nf% minting
def leakyCode : Impl := ctor_nf% leaky
def plainViewCode : List Tm := ctor_nf% plainView
def splitViewCode : List Tm := ctor_nf% splitView
def boxedViewCode : List Tm := ctor_nf% boxedView true
def toSplitCode : List Tm := ctor_nf% toSplit

end Pq
