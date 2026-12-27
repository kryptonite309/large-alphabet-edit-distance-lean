module
public import Solution.LTable00
public import Solution.LTable01
public import Solution.LTable02
public import Solution.LTable03
public import Solution.LTable04
public import Solution.LTable05
public import Solution.LTable06
public import Solution.LTable07
public import Solution.LTable08
public import Solution.LTable09
public import Solution.LTable10
public import Solution.LTable11
public import Solution.LTable12
public import Solution.LTable13
public import Solution.LTable14
public import Solution.LTable15
public import Solution.LTable16
public import Solution.LTable17
public import Solution.LTable18
public import Solution.LTable19
public import Solution.LTable20
public import Solution.LTable21
public import Solution.LTable22
public import Solution.LTable23
public import Solution.LTable24
public import Solution.LTable25
public import Solution.LTable26
public import Solution.LTable27

@[expose] public section

namespace Words.BS.Lift
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 80000000

theorem rows_ok : Rows row 0 112720 :=
  (Rows.join (Rows.join (Rows.join (Rows.join section0 (Rows.join section4096 section8192)) (Rows.join (Rows.join section12288 section16384) (Rows.join section20480 section24576))) (Rows.join (Rows.join section28672 (Rows.join section32768 section36864)) (Rows.join (Rows.join section40960 section45056) (Rows.join section49152 section53248)))) (Rows.join (Rows.join (Rows.join section57344 (Rows.join section61440 section65536)) (Rows.join (Rows.join section69632 section73728) (Rows.join section77824 section81920))) (Rows.join (Rows.join section86016 (Rows.join section90112 section94208)) (Rows.join (Rows.join section98304 section102400) (Rows.join section106496 section110592)))))

end Words.BS.Lift
