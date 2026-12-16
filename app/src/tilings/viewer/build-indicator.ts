const SHOW_DELAY_MS = 300;
const ANIMATION_GAP_MS = 150;

export function createBuildIndicator(onChange: (visible: boolean) => void) {
  let visible = false;
  let timer: ReturnType<typeof setTimeout> | undefined;

  const setVisible = (next: boolean) => {
    if (visible === next) return;
    visible = next;
    onChange(next);
  };

  return {
    update(building: boolean, retainAcrossFrames: boolean) {
      if (timer !== undefined) clearTimeout(timer);
      timer = undefined;
      if (building && !visible) {
        timer = setTimeout(() => {
          timer = undefined;
          setVisible(true);
        }, SHOW_DELAY_MS);
      } else if (!building && visible) {
        if (retainAcrossFrames) {
          timer = setTimeout(() => {
            timer = undefined;
            setVisible(false);
          }, ANIMATION_GAP_MS);
        } else {
          setVisible(false);
        }
      }
    },
    dispose() {
      if (timer !== undefined) clearTimeout(timer);
    },
  };
}
