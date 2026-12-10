import SeamPart0
import SeamPart1
import SeamPart2
import SeamPart3
import SeamPart4
import SeamPart5
import SeamPart6
import SeamPart7
import SeamPart8
import SeamPart9
import SeamPart10
import SeamPart11
import SeamPart12
import SeamPart13
import SeamPart14
import SeamPart15
import SeamPart16
import SeamPart17
import SeamPart18
import SeamPart19
import SeamPart20
import SeamPart21
import SeamPart22
import SeamPart23
import SeamPart24
import SeamPart25
import SeamPart26
import SeamPart27
import SeamLinks
namespace OMA.S_oeis_a225551.Seam.Edge
open TimedHandoff StraightTurn
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked : ∀ i < count,leafOK node count i=true := fun i h => (join (join (join (join seg0 (join seg512 seg1024)) (join (join seg1536 seg2048) (join seg2560 seg3072))) (join (join seg3584 (join seg4096 seg4608)) (join (join seg5120 seg5632) (join seg6144 seg6656)))) (join (join (join seg7168 (join seg7680 seg8192)) (join (join seg8704 seg9216) (join seg9728 seg10240))) (join (join seg10752 (join seg11264 seg11776)) (join (join seg12288 seg12800) (join seg13312 seg13824))))) i (by omega) h
end OMA.S_oeis_a225551.Seam.Edge
