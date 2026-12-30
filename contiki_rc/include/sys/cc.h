/* Minimal stand-in for os/sys/cc.h: just the macro that memb.h uses. */
#ifndef CC_H_
#define CC_H_
#define CC_CONCAT2(s1, s2) s1##s2
#define CC_CONCAT(s1, s2) CC_CONCAT2(s1, s2)
#endif
